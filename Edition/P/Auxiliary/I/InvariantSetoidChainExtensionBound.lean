/- Reading edition
Combines a quotient size decomposition with additivity of volume to bound the cost of
extending an ordered family of invariant setoids across additional labels.
-/

module

public import P.Auxiliary.S.SetoidRefinementValueBounds

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
open Flat (halfSupportIntegral)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem exists_quotient_complement [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : IsInvariant2 Γ σ) (hσ' : IsInvariant2 Γ σ') (ht : IsTransitiveMod Γ σ')
    (h : σ ≤ σ') : ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ logQuotientCard ρ + logQuotientCard σ' ≤ logQuotientCard σ := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ g a, π (hσ.perm_matrix g a) = hσ'.perm_matrix g (π a) := fun g a => Quotient.inductionOn a fun _ => rfl
  have hReachBase : ∀ b : Quotient σ', ∃ g, hσ'.perm_matrix g b = Quotient.mk σ' x₀ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ hg => Quotient.sound hg
  choose g hg using hReachBase
  let Fib := {a : Quotient σ // π a = Quotient.mk σ' x₀}
  let r : Quotient σ → Fib := fun a => ⟨hσ.perm_matrix (g (π a)) a, by rw [hπ, hg]⟩
  let back : Quotient σ' × Fib → Quotient σ := fun p => hσ.perm_matrix (g p.1)⁻¹ p.2
  have hPiBack : ∀ p, π (back p) = p.1 := fun p => by
    rw [hπ, p.2.2, ← hg p.1, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hinj : Function.Injective back := fun p p' hp => by
    have h1 : p.1 = p'.1 := by rw [← hPiBack p, hp, hPiBack]
    refine Prod.ext h1 (Subtype.ext ((hσ.perm_matrix (g p.1)⁻¹).injective ?_))
    simpa only [back, h1] using hp
  refine ⟨Setoid.ker fun x => r (Quotient.mk σ x), fun x x' hx => ?_, fun x x' hx => ?_, ?_⟩
  · exact congrArg r (Quotient.sound hx)
  · have h1 : π (Quotient.mk σ x) = π (Quotient.mk σ x') := Quotient.sound hx.1
    have h2 := congrArg Subtype.val (Setoid.ker_def.1 hx.2)
    simp only [r, h1, Equiv.apply_eq_iff_eq] at h2
    exact Quotient.exact h2
  · have h1 := Nat.card_le_card_of_injective _ hinj
    have h2 := Nat.card_le_card_of_injective _ (Setoid.kerLift_injective fun x => r (Quotient.mk σ x))
    have pos : ∀ s : Setoid Ω, 0 < Nat.card (Quotient s) := fun s =>
      have : Nonempty (Quotient s) := ⟨Quotient.mk s x₀⟩
      Nat.card_pos
    rw [Nat.card_prod] at h1
    rw [logQuotientCard, logQuotientCard, logQuotientCard, ← Real.log_mul (by exact_mod_cast (pos _).ne') (by exact_mod_cast (pos _).ne')]
    refine Real.log_le_log (by exact_mod_cast Nat.mul_pos (pos _) (pos _)) ?_
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans (by rwa [mul_comm])

omit [Fintype Ω] in
theorem log_card_quotient_top [Nonempty Ω] : logQuotientCard (⊤ : Setoid Ω) = 0 := by
  have : Subsingleton (Quotient (⊤ : Setoid Ω)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩
  have : Nonempty (Quotient (⊤ : Setoid Ω)) := ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
  rw [logQuotientCard, Nat.card_unique, Nat.cast_one, Real.log_one]

open Pointwise in
theorem volume_product_add (y : V → EuclideanPlane) (k : A → EuclideanPlane) {D : Finset V} {M : Finset A} (hD : D.Nonempty) (hM : M.Nonempty) :
    imageHalfSupportIntegral (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = imageHalfSupportIntegral y D + imageHalfSupportIntegral k M := by
  rw [imageHalfSupportIntegral, imageHalfSupportIntegral, imageHalfSupportIntegral, ← halfPerimeter_add (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def scaledGermValuation (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → EuclideanPlane) (k : A ⊕ C → EuclideanPlane) {s : V → Setoid Ω} {B : Finset V}

omit [DecidableEq A] [DecidableEq C] in
theorem half_support_integral_inl_le : halfSupportIntegral (k ∘ .inl) ≤ halfSupportIntegral k :=
  halfSupport_mono_hull _ _ fun a => subset_convexHull ℝ _ ⟨.inl a, rfl⟩

private theorem extension_value_step_le [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω} (hs : IsInvariant2 Γ (s u))
    (hσ' : IsInvariant2 Γ σ') (ht : IsTransitiveMod Γ σ') (h : s u ≤ σ') (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    quotientValue G w (fun p => y p.1 + k p.2) (scaledGermValuation s B (s u)) + (halfSupportIntegral k - halfSupportIntegral (k ∘ .inl)) * logQuotientCard σ' ≤
      quotientValue G w (fun p => y p.1 + k p.2) (scaledGermValuation s B σ') + (halfSupportIntegral k - halfSupportIntegral (k ∘ .inl)) * logQuotientCard (s u) := by
  classical
  obtain ⟨ρ, hρ, hRhoBound, hRhoComplement⟩ := exists_quotient_complement hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  have hD : D.Nonempty := ⟨u, mem_filter.2 ⟨hu, le_rfl⟩⟩
  let inlFinset : Finset (A ⊕ C) := univ.map Function.Embedding.inl
  have hInlNonempty : inlFinset.Nonempty := univ_nonempty.map
  have tell := refine_value_le G w (fun p => y p.1 + k p.2) (κ := scaledGermValuation s B σ') (σ := ρ) (hD.product hInlNonempty)
    (fun p hp => ?_) (D ×ˢ univ)
  · have hvol : imageHalfSupportIntegral k inlFinset = halfSupportIntegral (k ∘ .inl) := by
      rw [halfSupport_eq_halfPerimeter, imageHalfSupportIntegral, Set.range_comp]
      simp [inlFinset]
    have hVolumeUniv : imageHalfSupportIntegral k univ = halfSupportIntegral k := by rw [halfSupport_eq_halfPerimeter, imageHalfSupportIntegral, coe_univ, Set.image_univ]
    rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), volume_product_add y k hD hInlNonempty,
      volume_product_add y k hD (hInlNonempty.mono (subset_univ _)), hvol, hVolumeUniv] at tell
    have : Nonempty (V × (A ⊕ C)) := ⟨(u, .inl (Classical.arbitrary A))⟩
    have readCoordinate := quotient_value_antitone G w (fun p => y p.1 + k p.2) (κ := refineOn (scaledGermValuation s B σ') (D ×ˢ univ) ρ)
      (κ' := scaledGermValuation s B (s u)) ?_
    · nlinarith [mul_le_mul_of_nonneg_left hRhoComplement (sub_nonneg.2 (half_support_integral_inl_le k))]
    rintro ⟨v, a | c⟩
    · exact refine_on_le ..
    by_cases hWitness : v ∈ B
    · by_cases hvu : s v ≤ s u
      · rw [refine_on_of_mem _ _ (by simp [D, hWitness, hvu])]
        simp only [scaledGermValuation, hWitness, ite_true, sup_eq_right.2 hvu, sup_eq_right.2 (hvu.trans h)]
        exact hRhoBound
      · refine (refine_on_le ..).trans ?_
        simp only [scaledGermValuation, hWitness, ite_true, sup_eq_left.2 ((hnext v hWitness).resolve_left hvu)]
        exact le_sup_left
    · simp [scaledGermValuation, hWitness]
  · obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨a, -, ha⟩ := mem_map.1 hp2
    rw [show p = (p.1, .inl a) from Prod.ext rfl ha.symm]
    exact (mem_filter.1 hp1).2.trans hρ

theorem extension_value_le [Nonempty Ω] [Nonempty A] (hs : ∀ v, IsInvariant2 Γ (s v)) (ht : ∀ v ∈ B, IsTransitiveMod Γ (s v)) (ξ : V → ℝ)
    (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    quotientValue G w (fun p => y p.1 + k p.2) (scaledGermValuation s B (s u)) ≤
      quotientValue G w (fun p => y p.1 + k p.2) (scaledGermValuation s B ⊤) + (halfSupportIntegral k - halfSupportIntegral (k ∘ .inl)) * logQuotientCard (s u) := by
  classical
  induction hn : #(B.filter fun v => ¬s v ≤ s u) using Nat.strong_induction_on generalizing u with | _ n ih => ?_
  rcases (B.filter fun v => ¬s v ≤ s u).eq_empty_or_nonempty with h0 | hNonzero
  · have step := extension_value_step_le G w y k hu (hs u) invariant_top ((ht u hu).mono le_top) le_top
      fun v hWitness => .inl (by simpa using filter_eq_empty_iff.1 h0 hWitness)
    rwa [log_card_quotient_top, mul_zero, add_zero] at step
  · obtain ⟨u', hu', hMinXi⟩ := exists_min_image _ ξ hNonzero
    obtain ⟨hB, hu'u⟩ := mem_filter.1 hu'
    have huu' : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' hB) fun h => absurd (hξ u' hB u hu h) hu'u
    have step := extension_value_step_le G w y k hu (hs u) (hs u') (ht u' hB) huu' fun v hWitness =>
      (em (s v ≤ s u)).imp_right fun h => hξ u' hB v hWitness (hMinXi v (mem_filter.2 ⟨hWitness, h⟩))
    have hlt : #(B.filter fun v => ¬s v ≤ s u') < n := by
      rw [← hn]
      refine card_lt_card ⟨monotone_filter_right _ fun v _ h h' => h (h'.trans huu'), fun h => ?_⟩
      exact (mem_filter.1 (h hu')).2 le_rfl
    linarith [ih _ hlt hB rfl]

end AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
