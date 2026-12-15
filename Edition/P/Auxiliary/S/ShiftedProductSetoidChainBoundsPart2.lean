/- Reading edition
Builds a coarser invariant setoid splitting log quotient sizes, and bounds quotient values
for product configurations whose column setoids are joined with setoids from a monotone
invariant family.
-/

module

public import P.Auxiliary.R.RefinementQuotientValueBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Measure2
open Flat (halfSupportIntegral)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem exists_quotient_complement [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : IsInvariant2 Γ σ) (hσ' : IsInvariant2 Γ σ')
    (ht : IsTransitiveMod Γ σ') (h : σ ≤ σ') :
    ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ logQuotientCard ρ + logQuotientCard σ' ≤ logQuotientCard σ := by
  obtain ⟨x₀⟩ : Nonempty Ω := inferInstance
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ (g : Γ) a, π (hσ.perm_matrix g a) = hσ'.perm_matrix g (π a) := fun g a =>
    Quotient.inductionOn a fun _ => rfl
  have hg : ∀ b : Quotient σ', ∃ g : Γ, hσ'.perm_matrix g b = ⟦x₀⟧ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ => Quotient.sound
  choose g hg using hg
  let Fib := {a // π a = ⟦x₀⟧}
  let r : Quotient σ → Fib := fun a => ⟨hσ.perm_matrix (g (π a)) a, by rw [hπ, hg]⟩
  let f : Ω → Fib := fun x => r ⟦x⟧
  refine ⟨Setoid.ker f, fun x x' hx => congrArg r (Quotient.sound hx), fun x x' hx => ?_, ?_⟩
  · have e := congrArg Subtype.val hx.2
    change hσ.perm_matrix (g (π ⟦x⟧)) ⟦x⟧ = hσ.perm_matrix (g (π ⟦x'⟧)) ⟦x'⟧ at e
    rw [show π ⟦x⟧ = π ⟦x'⟧ from Quotient.sound hx.1] at e
    exact Quotient.exact ((hσ.perm_matrix _).injective e)
  have hb : ∀ b (a : Fib), π (hσ.perm_matrix (g b)⁻¹ a) = b := fun b a => by
    rw [hπ, a.2, ← hg b, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Equiv.Perm.one_apply]
  have hinj : Function.Injective fun p : Quotient σ' × Quotient (Setoid.ker f) =>
      hσ.perm_matrix (g p.1)⁻¹ (Setoid.kerLift f p.2).1 := by
    rintro ⟨b, a⟩ ⟨b', a'⟩ e
    obtain rfl : b = b' := (hb b _).symm.trans ((congrArg π e).trans (hb b' _))
    exact Prod.ext rfl (Setoid.kerLift_injective f (Subtype.ext ((hσ.perm_matrix _).injective e)))
  have hC := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod] at hC
  haveI : Nonempty (Quotient σ') := ⟨⟦x₀⟧⟩
  haveI : Nonempty (Quotient (Setoid.ker f)) := ⟨⟦x₀⟧⟩
  have h1 : (0 : ℝ) < Nat.card (Quotient (Setoid.ker f)) := Nat.cast_pos.2 Nat.card_pos
  have h2 : (0 : ℝ) < Nat.card (Quotient σ') := Nat.cast_pos.2 Nat.card_pos
  rw [logQuotientCard, logQuotientCard, logQuotientCard, ← Real.log_mul h1.ne' h2.ne']
  exact Real.log_le_log (mul_pos h1 h2) (by rw [mul_comm]; exact_mod_cast hC)

omit [Fintype Ω] in
theorem log_card_quotient_top [Nonempty Ω] : logQuotientCard (⊤ : Setoid Ω) = 0 := by
  rw [logQuotientCard, Nat.card_eq_one_iff_unique.2
    ⟨Quotient.subsingleton_iff.2 rfl, ⟨⟦Classical.arbitrary Ω⟧⟩⟩]
  simp

open Pointwise in
theorem volume_product_add (y : V → EuclideanPlane) (k : A → EuclideanPlane) {D : Finset V} {M : Finset A} (hD : D.Nonempty)
    (hM : M.Nonempty) :
    imageHalfSupportIntegral (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = imageHalfSupportIntegral y D + imageHalfSupportIntegral k M := by
  rw [imageHalfSupportIntegral, imageHalfSupportIntegral, imageHalfSupportIntegral, ← halfPerimeter_add (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def scaledGermValuation (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → EuclideanPlane) (k : A ⊕ C → EuclideanPlane) {s : V → Setoid Ω}
  {B : Finset V}

private theorem extension_value_step_le [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω}
    (hs : IsInvariant2 Γ (s u)) (hσ' : IsInvariant2 Γ σ') (ht : IsTransitiveMod Γ σ') (h : s u ≤ σ')
    (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    quotientValue G w (fun p => y p.1 + k p.2) (scaledGermValuation s B (s u)) + (halfSupportIntegral k - halfSupportIntegral (k ∘ .inl)) * logQuotientCard σ' ≤
      quotientValue G w (fun p => y p.1 + k p.2) (scaledGermValuation s B σ') + (halfSupportIntegral k - halfSupportIntegral (k ∘ .inl)) * logQuotientCard (s u) := by
  classical
  haveI : Nonempty V := ⟨u⟩
  obtain ⟨ρ, hRhoMem, hρ, hRhoAux⟩ := exists_quotient_complement hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  let M : Finset (A ⊕ C) := univ.image Sum.inl
  have huMem : u ∈ D := mem_filter.2 ⟨hu, le_rfl⟩
  have hM : M.Nonempty := univ_nonempty.image _
  have hle : ∀ p ∈ D ×ˢ M, scaledGermValuation s B σ' p ≤ ρ := by
    simp only [M, mem_product, mem_image]
    rintro ⟨v, c⟩ ⟨hWitness, a, -, rfl⟩
    exact (mem_filter.1 hWitness).2.trans hRhoMem
  have tell := refine_value_le G w (fun p => y p.1 + k p.2)
    ⟨(u, hM.choose), mem_product.2 ⟨huMem, hM.choose_spec⟩⟩ hle (D ×ˢ univ)
  rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), volume_product_add y k ⟨u, huMem⟩
    univ_nonempty, volume_product_add y k ⟨u, huMem⟩ hM] at tell
  have e1 : imageHalfSupportIntegral k univ = halfSupportIntegral k := by rw [halfSupport_eq_halfPerimeter, imageHalfSupportIntegral, coe_univ, Set.image_univ]
  have e2 : imageHalfSupportIntegral k M = halfSupportIntegral (k ∘ (Sum.inl : A → A ⊕ C)) := by
    show imageHalfSupportIntegral k (univ.image Sum.inl) = _
    rw [halfSupport_eq_halfPerimeter, imageHalfSupportIntegral, coe_image, coe_univ, Set.image_image, Set.image_univ]; try rfl
  have hc : halfSupportIntegral (k ∘ (Sum.inl : A → A ⊕ C)) ≤ halfSupportIntegral k :=
    halfSupport_mono_hull _ _ fun a => subset_convexHull ℝ _ ⟨_, rfl⟩
  have hk : ∀ p : V × (A ⊕ C), refineOn (scaledGermValuation s B σ') (D ×ˢ univ) ρ p ≤ scaledGermValuation s B (s u) p := by
    rintro ⟨v, c | c⟩
    · exact refine_on_le _ _ _ _
    by_cases hWitness : v ∈ B
    swap
    · simp [scaledGermValuation, hWitness]
    by_cases hvu : s v ≤ s u
    · simpa [refineOn, D, scaledGermValuation, hWitness, hvu, sup_eq_right.2 (hvu.trans h)] using hρ
    have h' := (hnext v hWitness).resolve_left hvu
    simp [refineOn, D, scaledGermValuation, hWitness, hvu, sup_eq_left.2 h', sup_eq_left.2 (h.trans h')]
  have anti := quotient_value_antitone G w (fun p => y p.1 + k p.2) hk
  have hcb := mul_le_mul_of_nonneg_left hRhoAux (sub_nonneg.2 hc)
  rw [e1, e2] at tell
  linarith

theorem extension_value_le [Nonempty Ω] [Nonempty A] (hs : ∀ v, IsInvariant2 Γ (s v)) (ht : ∀ v ∈ B, IsTransitiveMod Γ (s v))
    (ξ : V → ℝ) (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    quotientValue G w (fun p => y p.1 + k p.2) (scaledGermValuation s B (s u)) ≤
      quotientValue G w (fun p => y p.1 + k p.2) (scaledGermValuation s B ⊤) + (halfSupportIntegral k - halfSupportIntegral (k ∘ .inl)) * logQuotientCard (s u) := by
  classical
  induction hn : (B.filter fun v => ¬ s v ≤ s u).card using Nat.strong_induction_on
    generalizing u with
  | _ n ih =>
    rcases (B.filter fun v => ¬ s v ≤ s u).eq_empty_or_nonempty with hE | hE
    · have := extension_value_step_le G w y k hu (hs u) invariant_top ((ht u hu).mono le_top) le_top fun v hWitness =>
        .inl (not_not.1 (filter_eq_empty_iff.1 hE hWitness))
      rw [log_card_quotient_top] at this
      linarith
    obtain ⟨u', hMemFilter, hMin⟩ := exists_min_image _ ξ hE
    obtain ⟨hMemU3, hu'⟩ := mem_filter.1 hMemFilter
    have hle : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' hMemU3) fun h' =>
      absurd (hξ u' hMemU3 u hu h') hu'
    have hlt : (B.filter fun v => ¬ s v ≤ s u').card < n := hn ▸ card_lt_card
      ⟨fun v hWitness => mem_filter.2 ⟨(mem_filter.1 hWitness).1, fun h' => (mem_filter.1 hWitness).2 (h'.trans hle)⟩,
        fun h' => (mem_filter.1 (h' hMemFilter)).2 le_rfl⟩
    have ih' := ih _ hlt (u := u') hMemU3 rfl
    have step := extension_value_step_le G w y k hu (hs u) (hs u') (ht u' hMemU3) hle fun v hWitness => by
      by_cases hc : s v ≤ s u
      · exact .inl hc
      · exact .inr (hξ u' hMemU3 v hWitness (hMin v (mem_filter.2 ⟨hWitness, hc⟩)))
    linarith

end AuxiliaryTheory.PlanarValuation.Measure2
