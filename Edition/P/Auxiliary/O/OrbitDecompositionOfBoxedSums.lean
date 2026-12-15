/- Reading edition
Uses the partner involution on index and orientation pairs to choose orbit
representatives, rewriting weighted sums over box tensors as sums over invariant data
times products of per-orbit local factors.
-/

module

public import P.Auxiliary.P.PermutationCertificateBoxConsistency

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.HeightTransfer2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace CycleLabelDecomposition
variable (C : CycleLabelDecomposition π)
def partner2 (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev DegreeCompatible := {p : J × Bool // ¬ C.isAscending p.2 p.1}
lemma partner_fixed_iff (p : J × Bool) : C.partner2 p = p ↔ C.σ p.2 p.1 = p.1 := by
  simp [partner2, Prod.ext_iff]
lemma partner_partner (p : J × Bool) : C.partner2 (C.partner2 p) = p := by
  simp [partner2, C.inv]
lemma partner_orientation_spec (p : J × Bool) : C.partner2 (C.partner2 p) = p ∧ (C.partner2 p = p → ¬ C.isAscending p.2 p.1) ∧
    (C.partner2 p ≠ p → (¬ C.isAscending (C.partner2 p).2 (C.partner2 p).1 ↔ ¬ ¬ C.isAscending p.2 p.1)) := by
  exact ⟨C.partner_partner p, fun e r => C.ne_of_isAscending r ((C.partner_fixed_iff p).1 e),
    fun n => not_congr (C.isAscending_partner_iff_not (mt (C.partner_fixed_iff p).2 n))⟩
def rep (p : J × Bool) : C.DegreeCompatible :=
  if h : C.isAscending p.2 p.1 then ⟨C.partner2 p, fun t => (C.isAscending_partner_iff_not (C.ne_of_isAscending h)).1 t h⟩ else ⟨p, h⟩
lemma rep_of_representative (r : C.DegreeCompatible) : C.rep r.1 = r := by
  simp [rep, r.2]
lemma rep_partner (p : J × Bool) : C.rep (C.partner2 p) = C.rep p := by
  by_cases e : C.partner2 p = p
  · rw [e]
  have t := C.isAscending_partner_iff_not (mt (C.partner_fixed_iff p).2 e)
  unfold rep
  by_cases r : C.isAscending p.2 p.1 <;> simp_all [CycleLabelDecomposition.partner2, C.inv]
lemma rep_eq_self_or_partner (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.partner2 p := by
  unfold rep; split_ifs <;> simp

lemma sum_invariant_eq_sum_representatives {V : Type} [Fintype V] (G : (J × Bool → V) → LaurentPoly) :
    ∑ m : J × Bool → V, indicator2 (∀ p, m p = m (C.partner2 p)) * G m =
      ∑ μ : C.DegreeCompatible → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun μ p => μ (C.rep p)) (fun μ ν e => funext fun r => by
    simpa [C.rep_of_representative] using congrFun e r.1) _ _ (fun m hm => ?_) fun μ => by simp [C.rep_partner]).symm
  rw [bool_indicator_of_false fun hs => hm ⟨fun r => m r.1, funext fun p => ?_⟩, zero_mul]
  rcases C.rep_eq_self_or_partner p with e | e <;> simp [e, ← hs]
end CycleLabelDecomposition

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
  (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (MaskPayloadIndex R w ⊕ Bool × L → F) → LaurentPoly) (c : J → Option (Bool × Fin τ) → F)

def combinedTensor (x : J × Bool × L → F) (y : (J × BoxRow R) × BoxColumn R τ w → F) : LaurentPoly :=
  ∏ j, boxTensor e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def spliceInputs (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def CycleLabelDecomposition.certificateBoxes (C : CycleLabelDecomposition π) (m : J × Bool → MaskPayloadIndex R w → F) : (J × BoxRow R) × BoxColumn R τ w → F :=
  batchedBoxCoord e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def CycleLabelDecomposition.point2 (C : CycleLabelDecomposition π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : MaskPayloadIndex R w → F) : LaurentPoly :=
  if C.partner2 r = r then indicator2 (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.partner2 r) r)))

def RespectsMask : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma payload_zero_of_mask_inactive (h2 : RespectsMask A) {g g' m x} (h : orientedFactor A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  have t0 := (zmod2_eq_zero_or_one _).resolve_right t
  unfold orientedFactor at h
  split_ifs at h
  iterate 2 exact h2 _ (m ∘ Sum.inl) (m ∘ Sum.inr) x (by rwa [Sum.elim_comp_inl_inr]) j i t0
  rw [(of_indicator_ne_zero h).1]; rfl

lemma local_checks_iff_eq_boxes (hk : card J ≤ 2 ^ k) (h : EncodesPermutation c π) (C : CycleLabelDecomposition π) (y : (J × BoxRow R) × BoxColumn R τ w → F)
    (m : J → Bool × MaskPayloadIndex R w → F) :
    (∀ j, ValidBox e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = batchedBoxCoord e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun H => funext fun p => (H p.1.1).1 (p.1.2, p.2), ?_⟩
  rintro rfl j
  refine ⟨fun _ => rfl, ?_, fun t p => ?_⟩
  · simpa [funext (C.decode_certificate_labels hk j _)] using (C.component2 C.a).2 rfl (π⁻¹ j)
  · have : π⁻¹ j = j := Equiv.Perm.inv_eq_iff_eq.2 (h.idle j t).symm
    simp [CycleLabelDecomposition.u, this]

theorem change_support_weight_bound (hk : card J ≤ 2 ^ k) (h2 : RespectsMask A) (h : EncodesPermutation c π) (C : CycleLabelDecomposition π) (x y) :
    combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y = ∑ v, ∑ m : J × Bool → MaskPayloadIndex R w → F, indicator2 (∀ p, m p = m (C.partner2 p)) *
      (indicator2 (y = C.certificateBoxes e₁ e₂ e₃ c m) *
        ∏ p, orientedFactor A (indicator2 (C.isAscending p.2 p.1)) (indicator2 (C.isAscending p.2 (C.σ p.2 p.1))) (m p) (spliceInputs x v p)) := by
  simp only [combinedTensor, boxTensor, Fintype.prod_sum, Finset.sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum_uncurry]
  · refine Fintype.sum_congr _ _ fun v => ?_
    rw [sum_curry_prod]
    refine Fintype.sum_congr _ _ fun m => ?_
    simp only [branchSpace, prod_mul_distrib, prod_boolIndicator, Sum.elim_inl, Sum.elim_inr, C.comparison_eq_ascending_indicator hk,
      Bool.cond_true, Bool.cond_false, Fintype.prod_prod_type, spliceInputs, CycleLabelDecomposition.certificateBoxes]
    rw [bool_indicator_congr (local_checks_iff_eq_boxes e₁ e₂ e₃ hk h C y _),
      mul_comm (indicator2 (∀ p : J × Bool, m p = m (C.partner2 p)))]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
    rw [of_indicator_ne_zero (left_ne_zero_of_mul z), consistency_eq_invariance_indicator e₁ e₂ e₃ hk h C _ fun s j i l t => payload_zero_of_mask_inactive h2
      (prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul z) j (mem_univ _)) s
        (mem_univ _)) i l t]
    exact bool_indicator_congr ⟨fun H p => funext fun q => H p.2 p.1 q, fun H s j q => congrFun (H (j, s)) q⟩
  · intro U hU
    refine Finset.sum_eq_zero fun V _ => Finset.sum_eq_zero fun M _ => ?_
    by_contra n
    have ok := fun j => of_indicator_ne_zero (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul n) j (mem_univ j)))
    have hy : y = batchedBoxCoord e₁ e₂ e₃ c U M := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact hU (labels_eq_certificate_of_consistent e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2)
      (hy ▸ right_ne_zero_of_mul n))

lemma prod_local_eq_prod_orbits (C : CycleLabelDecomposition π) (μ : C.DegreeCompatible → MaskPayloadIndex R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, orientedFactor A (indicator2 (C.isAscending p.2 p.1)) (indicator2 (C.isAscending p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.DegreeCompatible, C.point2 A X r (μ r) := by
  rw [prod_pair C.partner_orientation_spec]
  refine Finset.prod_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_partner, C.rep_of_representative]
  have z : (0 : F) ≠ 1 := by decide
  by_cases e : C.partner2 r.1 = r.1
  · simp [orientedFactor, CycleLabelDecomposition.point2, e, (C.partner_fixed_iff _).1 e, r.2, z, funext_iff]
  · have e' : C.σ r.1.2 r.1.1 ≠ r.1.1 := mt (C.partner_fixed_iff _).2 e
    simp [orientedFactor, CycleLabelDecomposition.point2, CycleLabelDecomposition.partner2, e', r.2, z, C.isAscending_partner_iff_not e', C.inv, Prod.ext_iff, mul_comm]

theorem weighted_sum_eq_sum_orbit_products (hk : card J ≤ 2 ^ k) (h2 : RespectsMask A) (h : EncodesPermutation c π) (C : CycleLabelDecomposition π) (x)
    (G : ((J × BoxRow R) × BoxColumn R τ w → F) → LaurentPoly) : ∑ y, G y * (combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y) =
      ∑ v, ∑ μ : C.DegreeCompatible → MaskPayloadIndex R w → F, G (C.certificateBoxes e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.DegreeCompatible, C.point2 A (spliceInputs x v) r (μ r) := by
  simp only [change_support_weight_bound e₁ e₂ e₃ hk h2 h C, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun v => ?_
  rw [Finset.sum_comm]
  simp only [mul_left_comm _ (indicator2 (_ = _)), sum_indicator_eq_mul_right]
  simp only [mul_left_comm (G _), C.sum_invariant_eq_sum_representatives, prod_local_eq_prod_orbits]

lemma exists_invariant_data_of_nonzero (hk : card J ≤ 2 ^ k) (h2 : RespectsMask A) (h : EncodesPermutation c π) (C : CycleLabelDecomposition π) {x y}
    (n : combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y ≠ 0) :
    ∃ m : J × Bool → MaskPayloadIndex R w → F, (∀ p, m p = m (C.partner2 p)) ∧ y = C.certificateBoxes e₁ e₂ e₃ c m := by
  rw [change_support_weight_bound e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, of_indicator_ne_zero (left_ne_zero_of_mul n), of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma permutation_eq_indicator_as_sum (C : CycleLabelDecomposition π) (x : J × Bool × L → F) :
    (indicator2 (∀ y i, x (y, false, i) = x (π y, true, i)) : LaurentPoly) =
      ∑ v, indicator2 (∀ p i, spliceInputs x v p (false, i) = spliceInputs x v (C.partner2 p) (true, i)) := by
  refine (sum_indicator_unique (fun v H y i => ?_) fun H => ⟨fun q => x (C.σ false q.1, false, q.2),
    ?_, fun v H' => funext fun q => ?_⟩).symm
  · simpa [spliceInputs, CycleLabelDecomposition.partner2, C.comp] using (H (y, false) i).trans (H (C.σ false y, true) i)
  · rintro ⟨y, _ | _⟩ i <;> simp [spliceInputs, CycleLabelDecomposition.partner2, C.inv, H, ← C.comp]
  · simpa [spliceInputs, CycleLabelDecomposition.partner2, C.inv] using (H' (C.σ false q.1, false) q.2).symm

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
