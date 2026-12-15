/- Reading edition
Defines tensors by summing weights over common fibers and proves valuation comparisons
under coordinate factorization, quotient coarsening, and selective partition refinement.
-/

module

public import P.Auxiliary.E.EquivariantCoordinateValueGain

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
open Flat (halfSupportIntegral)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def fiberSumTensor (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ := ∑ x, if ∀ p, z p = f p x then w x else 0

theorem ite_eq_of_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

open Classical in
theorem rat_restricts_of_fiber_relations [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : RatRestricts S (fiberSumTensor w f) := by
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, localApply, fiberSumTensor, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single fun p => f p x]
  · have key : ∀ p, (∃ x', f p x' = f p x ∧ R p (z p) x') ↔ R p (z p) x :=
      fun p => ⟨fun ⟨x', h, h'⟩ => hR p _ x' x h h', fun h => ⟨x, rfl, h⟩⟩
    simp [key, Fintype.prod_boole]
  · intro b _ hb
    rw [ite_eq_right fun h => hb (funext h), mul_zero]
  · simp

omit [DecidableEq P] in
theorem exists_preimage_of_fiber_sum_ne_zero {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : fiberSumTensor w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun h' => hx (ite_eq_right h')⟩

omit [DecidableEq P] in
theorem fiber_sum_ne_zero_of_injective {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0) (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    fiberSumTensor w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => f p x, ?_⟩
  rw [fiberSumTensor, sum_eq_single x]
  · simpa using hx
  · exact fun x' _ h => ite_eq_right fun h' => h (hf x x' h').symm
  · simp

theorem fiber_sum_val_le_of_factorization {Q : Type} (F : TensorValuation Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)] (w : Ω → ℚ)
    (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨ ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (mkLabeled (fiberSumTensor w f') y') ≤ F.val (mkLabeled (fiberSumTensor w f) y) := by
  classical
  have h' : ∀ p', ∃ p, (∀ x x', f p x = f p x' → f' p' x = f' p' x') ∧
      ((∀ x x', f' p' x = f' p' x') ∨ y p = y' p') := fun p' => by
    rcases h p' with hc | ⟨p, hp, hr⟩
    exacts [⟨Classical.arbitrary P, fun x x' _ => hc x x', .inl hc⟩, ⟨p, hr, .inr hp⟩]
  choose π hGood2 hConstantOrAlternative using h'
  have merge : F.val (mkLabeled (fiberSumTensor w f') (y ∘ π)) ≤ F.val (mkLabeled (fiberSumTensor w f) y) := by
    rw [← F.push']
    refine F.upper_companion (rat_restricts_of_fiber_relations w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x) ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans (hGood2 p' x x' hx)
    · refine sum_congr rfl fun x _ => ite_eq_of_iff ⟨?_, fun hz p' => hz _ p' rfl⟩
      rintro hz p p' rfl
      exact hz p'
  have move := F.val_le_move_all (fiberSumTensor w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' => by
    obtain ⟨x, hx⟩ := exists_preimage_of_fiber_sum_ne_zero hz
    exact mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  rw [sum_eq_zero, add_zero] at move
  · exact move.trans merge
  intro p' _
  rcases hConstantOrAlternative p' with hc | hp
  · have hcard : #(univ.image (f' p')) ≤ 1 := card_le_one.2 (by simpa using hc)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h0 <;> simp [h0]
  · rw [Function.comp, hp, F.d_self, mul_zero]

scoped instance quotientFintype (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def logQuotientCard (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def quotientValue (G : Flat) (w : Ω → ℚ) (y : P → EuclideanPlane) (κ : P → Setoid Ω) : ℝ :=
  G.val (mkLabeled (fiberSumTensor w fun p => Quotient.mk (κ p)) y)

def refineOn (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω := if p ∈ N then κ p ⊓ σ else κ p

def imageHalfSupportIntegral (y : P → EuclideanPlane) (S : Finset P) : ℝ := halfSupportIntegral2 (y '' S)

omit [Fintype Ω] in
theorem log_quotient_card_nonneg (s : Setoid Ω) : 0 ≤ logQuotientCard s := Real.log_natCast_nonneg _

theorem log_quotient_card_antitone {s s' : Setoid Ω} (h : s ≤ s') : logQuotientCard s' ≤ logQuotientCard s := by
  have hle : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective (Quotient.map id h) fun a => Quotient.inductionOn a fun x => ⟨⟦x⟧, rfl⟩
  rcases Nat.eq_zero_or_pos (Nat.card (Quotient s')) with h0 | h0
  · rw [logQuotientCard, h0, Nat.cast_zero, Real.log_zero]
    exact log_quotient_card_nonneg s
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)

omit [Fintype Ω] [Fintype P] in
theorem refine_on_of_mem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    refineOn κ N σ p = κ p ⊓ σ := ite_eq_left h

omit [Fintype Ω] [Fintype P] in
theorem refine_on_of_not_mem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    refineOn κ N σ p = κ p := ite_eq_right h

omit [Fintype Ω] [Fintype P] in
theorem refine_on_le (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : refineOn κ N σ p ≤ κ p := by
  unfold refineOn
  split_ifs
  exacts [inf_le_left, le_rfl]

omit [Fintype Ω] [Fintype P] in
theorem le_refine_on {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p) (h' : p ∈ N → s ≤ σ) :
    s ≤ refineOn κ N σ p := by
  unfold refineOn
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem refine_on_empty (κ : P → Setoid Ω) (σ : Setoid Ω) : refineOn κ ∅ σ = κ := by
  funext p
  simp [refineOn]

omit [Fintype Ω] [Fintype P] in
theorem refine_on_insert (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    refineOn κ (insert q N) σ = refineOn (refineOn κ N σ) {q} σ := by
  funext p
  by_cases hq : p = q <;> by_cases hN : p ∈ N <;> simp_all [refineOn]

omit [Fintype P] [DecidableEq P] in
theorem half_support_restrict_eq_volume (y : P → EuclideanPlane) (S : Finset P) : (halfSupportIntegral fun v : S => y v) = imageHalfSupportIntegral y S := by
  rw [halfSupport_eq_halfPerimeter, imageHalfSupportIntegral, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem volume_le_half_support_of_mem_hull {y : P → EuclideanPlane} {S : Finset P} {y' : P' → EuclideanPlane} (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    imageHalfSupportIntegral y S ≤ halfSupportIntegral y' :=
  half_support_restrict_eq_volume y S ▸ halfSupport_mono_hull _ _ fun p => h p p.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem half_support_le_volume_of_covered {y : P → EuclideanPlane} {S : Finset P} {y' : P' → EuclideanPlane} (h : ∀ i, ∃ p ∈ S, y p = y' i) : halfSupportIntegral y' ≤ imageHalfSupportIntegral y S :=
  half_support_restrict_eq_volume y S ▸ halfSupport_mono_hull _ _ fun i =>
    let ⟨p, hp, e⟩ := h i
    subset_convexHull ℝ _ ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem quotient_value_le_of_factorization [Nonempty P] {y : P → EuclideanPlane} {y' : P' → EuclideanPlane} {κ : P → Setoid Ω} {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : quotientValue G w y' κ' ≤ quotientValue G w y κ := by
  refine fiber_sum_val_le_of_factorization G.toTensorValuation w _ _ y y' fun p' => (h p').imp (fun h0 x x' => Quotient.sound ?_) ?_
  · rw [h0]; trivial
  · rintro ⟨p, hp, hle⟩
    exact ⟨p, hp, fun x x' hx => Quotient.sound (hle (Quotient.exact hx))⟩

theorem quotient_value_antitone [Nonempty P] (y : P → EuclideanPlane) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    quotientValue G w y κ' ≤ quotientValue G w y κ :=
  quotient_value_le_of_factorization G w fun p => .inr ⟨p, rfl, h p⟩

theorem fiber_sum_val_eq_kernel_value [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → EuclideanPlane) :
    G.val (mkLabeled (fiberSumTensor w f) y) = quotientValue G w y fun p => Setoid.ker (f p) :=
  le_antisymm (fiber_sum_val_le_of_factorization G.toTensorValuation w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.exact h⟩)
    (fiber_sum_val_le_of_factorization G.toTensorValuation w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.sound h⟩)

theorem quotient_value_nonpos_of_single (y : P → EuclideanPlane) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) : quotientValue G w y κ ≤ 0 := by
  have h1 : quotientValue G w y κ ≤ quotientValue G w (fun _ : Unit => y u) fun _ => κ u := quotient_value_le_of_factorization G w fun p => by
    by_cases hp : p = u
    exacts [.inr ⟨(), by rw [hp], by rw [hp]⟩, .inl (h p hp)]
  exact h1.trans (G.preservesRelation2 _ _ fun _ _ => rfl).le

end AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
