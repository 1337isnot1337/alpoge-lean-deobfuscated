/- Reading edition
Develops Laurent expansions in a uniformizer at a place, proving expansion identities,
regularity of remainders, residue independence from the uniformizer, and order formulas
for derivatives.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2.LaurentExpansion2

open ArithmeticCore.ValuedFunctionFields

section Local

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsCurveFunctionField K L]

theorem ne_zero_of_order_one3 (P : Place5 K L) {z : L} (hz : P.order3 z = 1) : z ≠ 0 := by
  intro h
  rw [h, Place5.valuation_order_zero] at hz
  exact absurd hz (by norm_num)

theorem val_zero2 (hL : FunctionFieldInputs) (P : Place5 K L) : P.val (0 : L) = 0 := by
  simpa using P.valuation_algebraMap_eq_one3 hL.existence3 hL.dualSpan hL.valZero hL.valMul (0 : K)

theorem normalized_tail_zero (hL : FunctionFieldInputs) (P : Place5 K L) (z : L) (n : ℕ) : P.normalizedTail z 0 n = 0 := by
  induction n with
  | zero => simp [Place5.normalizedTail]
  | succ n ih => simp [Place5.normalizedTail, ih, val_zero2 hL P]

theorem laurent_coeff_zero6 (hL : FunctionFieldInputs) (P : Place5 K L) (z : L) (i : ℤ) : P.laurentCoeff z i 0 = 0 := by
  unfold Place5.laurentCoeff
  split_ifs
  · rfl
  · rw [normalized_tail_zero hL P, val_zero2 hL P]

theorem regular_expansion_remainder (hL : FunctionFieldInputs) (P : Place5 K L) {z : L} (hz : P.order3 z = 1) (f : L) (n : ℕ) :
    P.OrderAtLeast3 0 (P.normalizedTail z f n) := by
  have hazNe := ne_zero_of_order_one3 P hz
  induction n with
  | zero =>
    change P.OrderAtLeast3 0 (f * z ^ (-(P.order3 f)))
    by_cases hf : f = 0
    · exact Or.inl (by simp [hf])
    · right
      rw [hL.existence3 K L P _ _ hf (zpow_ne_zero _ hazNe), P.order_zpow2 hL.existence3 hazNe, hz]
      omega
  | succ n ih =>
    change P.OrderAtLeast3 0 ((P.normalizedTail z f n - algebraMap K L (P.val (P.normalizedTail z f n))) / z)
    by_cases h0 : P.normalizedTail z f n - algebraMap K L (P.val (P.normalizedTail z f n)) = 0
    · exact Or.inl (by rw [h0, zero_div])
    · have h1 := (P.sub_val_upperTail hL.valMul ih).resolve_left h0
      right
      rw [P.order_div9 hL.existence3 h0 hazNe, hz]
      omega

theorem laurent_expansion_eq (P : Place5 K L) {z : L} (hz : P.order3 z = 1) (f : L)
    (n : ℕ) : f = (∑ l ∈ Finset.Ico (P.order3 f) (P.order3 f + n),
      algebraMap K L (P.laurentCoeff z l f) * z ^ l) + z ^ (P.order3 f + n) * P.normalizedTail z f n := by
  have hazNe := ne_zero_of_order_one3 P hz
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, Place5.normalizedTail]
    rw [mul_left_comm, ← zpow_add₀ hazNe, add_neg_cancel, zpow_zero, mul_one]
  | succ n ih =>
    have hI : Finset.Ico (P.order3 f) (P.order3 f + ((n + 1 : ℕ) : ℤ)) =
        insert (P.order3 f + n) (Finset.Ico (P.order3 f) (P.order3 f + n)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    have hc : P.laurentCoeff z (P.order3 f + n) f = P.val (P.normalizedTail z f n) := by
      unfold Place5.laurentCoeff
      split_ifs with h
      · omega
      · rw [add_sub_cancel_left, Int.toNat_natCast]
    have hr : P.normalizedTail z f (n + 1) * z = P.normalizedTail z f n - algebraMap K L (P.val (P.normalizedTail z f n)) :=
      div_mul_cancel₀ _ hazNe
    have key : z ^ (P.order3 f + n) * P.normalizedTail z f n = algebraMap K L (P.val (P.normalizedTail z f n)) *
        z ^ (P.order3 f + n) + z ^ (P.order3 f + ((n + 1 : ℕ) : ℤ)) * P.normalizedTail z f (n + 1) := by
      push_cast
      rw [← add_assoc, zpow_add_one₀ hazNe]
      linear_combination (-(z ^ (P.order3 f + n))) * hr
    rw [hI, Finset.sum_insert (by simp), hc]
    calc f = _ := ih
      _ = _ := by rw [key]; ring

theorem regular_deriv_of_change_uniformizer (hL : FunctionFieldInputs) (P : Place5 K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : ExtendsDerivation b a) {z w : L} (hz : P.order3 z = 1) (hw : P.order3 w = 1) (ha : P.OrderAtLeast3 0 (a z)) :
    P.OrderAtLeast3 0 (a w) := by
  have h1 := (hL.latticeFrame K L P z a b hz hab).1.mpr ((hL.hMemIff K L P _).mpr ha)
  have hw' : w ∈ P.R := (hL.hMemIff K L P w).mpr (Or.inr (by rw [hw]; norm_num))
  exact (hL.hMemIff K L P _).mp (h1 w hw')

theorem order_ge_twice_order_deriv_uniformizer (hL : FunctionFieldInputs) (X : Frame K L) {q : L} (hq : q ∈ X.R 2 0) (P : Place5 K L)
    {z : L} (hz : P.order3 z = 1) : P.OrderAtLeast3 (2 * P.order3 (X.D z)) q := by
  have hq' : q ∈ riemannRochSpace2 K ((2 : ℤ) • X.K + 0) := hq
  have h := (hL.spaceMono K L _ q).mp hq' P
  have hK := hL.valSub2 K L X P z hz
  convert h using 1
  simp [hK]

theorem residue_eq_zero_of_regular_derivation (hL : FunctionFieldInputs) (X : Frame K L) (a : Derivation ℤ L L) {q : L}
    (hq : q ∈ X.R 2 0) (P : Place5 K L) {z : L} (hz : P.order3 z = 1) (ha : P.OrderAtLeast3 0 (a z)) :
    X.residue4 P (q * a z / X.D z) = 0 := by
  have hD := X.derivation_ne_zero_of_order_one3 hL.valZero hL.valMul2 hL.valInv P hz
  have hK := hL.valSub2 K L X P z hz
  apply hL.basisSpec K L X P
  rw [hK, neg_neg, div_eq_mul_inv]
  have hi : P.OrderAtLeast3 (-P.order3 (X.D z)) (X.D z)⁻¹ := Or.inr (le_of_eq (P.valuation_order_inv hL.existence3 hD).symm)
  have h1 := P.bounded_mul67 hL.existence3 (P.bounded_mul67 hL.existence3 (order_ge_twice_order_deriv_uniformizer hL X hq P hz) ha) hi
  exact P.bounded_mono232 (by omega) h1

theorem residue_indep_of_uniformizer (hL : FunctionFieldInputs) (X : Frame K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : ExtendsDerivation b a) {q : L} (hq : q ∈ X.R 2 0) (P : Place5 K L) {z w : L} (hz : P.order3 z = 1)
    (hw : P.order3 w = 1) : X.residue4 P (q * a z / X.D z) = X.residue4 P (q * a w / X.D w) := by
  have hDz := X.derivation_ne_zero_of_order_one3 hL.valZero hL.valMul2 hL.valInv P hz
  have hXProp := X.derivation_ne_zero_of_order_one3 hL.valZero hL.valMul2 hL.valInv P hw
  let δ : Derivation ℤ L L := a - (a w / X.D w) • X.D.restrictScalars ℤ
  have hδ : ∀ y, δ y = a y - a w / X.D w * X.D y := fun y => rfl
  have hBDelta : ExtendsDerivation b δ := fun y => by rw [hδ, hab y, X.D.map_algebraMap, mul_zero, sub_zero]
  have hDeltaZero : P.OrderAtLeast3 0 (δ w) := Or.inl (by rw [hδ, div_mul_cancel₀ _ hXProp, sub_self])
  have h0 := residue_eq_zero_of_regular_derivation hL X δ hq P hz (regular_deriv_of_change_uniformizer hL P b δ hBDelta hw hz hDeltaZero)
  have he : q * a z / X.D z = q * a w / X.D w + q * δ z / X.D z := by
    rw [hδ]
    field_simp
    ring
  rw [he, (hL.basisData3 K L X P _ _ 0).1, h0, add_zero]

theorem order_deriv_of_uniformizer_pole (hL : FunctionFieldInputs) (P : Place5 K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : ExtendsDerivation b a) {z : L} (hz : P.order3 z = 1) {e : ℤ} (hazNe : a z ≠ 0) (he : P.order3 (a z) = -e)
    (he1 : 1 ≤ e) {f : L} (hf : f ≠ 0) (hn : P.order3 f ≠ 0) :
    a f ≠ 0 ∧ P.order3 (a f) = P.order3 f - 1 - e := by
  have hch : CharZero K := IsCurveFunctionField.charZero3 (F := L)
  have hD := (hL.latticeFrame K L P z a b hz hab).2 f
  have hfc : ∀ i < P.order3 f, P.laurentCoeff z i f = 0 := fun i hi => by
    simp [Place5.laurentCoeff, hi]
  have hCoeffZero : ∀ i < P.order3 f - 1 - e, P.laurentCoeff z i (a f) = 0 := by
    intro i hi
    rw [hD, hfc i (by omega), map_zero, zero_add, he, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  have htop : P.laurentCoeff z (P.order3 f - 1 - e) (a f) ≠ 0 := by
    rw [hD, hfc _ (by omega), map_zero, zero_add, he,
      show P.order3 f - 1 - e + 1 - P.order3 f = -e by ring, Finset.Icc_self, Finset.sum_singleton,
      show P.order3 f - 1 - e - -e + 1 = P.order3 f by ring]
    have h1 := (hL.latticeWitness K L P z (a z) hz hazNe).2
    have h2 := (hL.latticeWitness K L P z f hz hf).2
    rw [he] at h1
    exact mul_ne_zero (mul_ne_zero h1 (Int.cast_ne_zero.mpr hn)) h2
  have haf : a f ≠ 0 := fun h => htop (by rw [h, laurent_coeff_zero6 hL])
  refine ⟨haf, ?_⟩
  have h3 := hL.latticeWitness K L P z (a f) hz haf
  rcases lt_trichotomy (P.order3 (a f)) (P.order3 f - 1 - e) with h | h | h
  · exact absurd (hCoeffZero _ h) h3.2
  · exact h
  · exact absurd (h3.1 _ h) htop

theorem regular_derivative_of_uniformizer (hL : FunctionFieldInputs) (P : Place5 K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : ExtendsDerivation b a) (A : Subring L) (hA : ∀ f ∈ A, a f ∈ A) (hR : ∀ f ∈ A, P.OrderAtLeast3 0 f)
    (hfr : ∀ y : L, ∃ u ∈ A, ∃ s ∈ A, y = u / s) {z : L} (hz : P.order3 z = 1) : P.OrderAtLeast3 0 (a z) := by
  by_contra H
  have hazNe : a z ≠ 0 := fun h => H (Or.inl h)
  have hneg : P.order3 (a z) < 0 := by
    by_contra h'
    exact H (Or.inr (by omega))
  set e := -P.order3 (a z) with heDef2
  have he : P.order3 (a z) = -e := by omega
  have he1 : 1 ≤ e := by omega
  have hJointNonneg : ∀ f ∈ A, f ≠ 0 → 0 ≤ P.order3 f := fun f hf h0 => (hR f hf).resolve_left h0
  have hDvd : ∀ N : ℕ, ∀ f ∈ A, f ≠ 0 → P.order3 f = N → (e + 1) ∣ P.order3 f := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro f hf h0 hN
      by_cases hNZero2 : N = 0
      · rw [hN, hNZero2]
        exact dvd_zero _
      have ⟨haf, hBoundAux14⟩ := order_deriv_of_uniformizer_pole hL P b a hab hz hazNe he he1 h0 (by omega)
      have hpos := hJointNonneg _ (hA f hf) haf
      have h1 := ih (P.order3 (a f)).toNat (by omega) _ (hA f hf) haf (by omega)
      have h2 : P.order3 f = P.order3 (a f) + (e + 1) := by omega
      rw [h2]
      exact dvd_add h1 (dvd_refl _)
  obtain ⟨u, hu, s, hs, hRepresentation7⟩ := hfr z
  have hz' := ne_zero_of_order_one3 P hz
  have hs0 : s ≠ 0 := fun h => hz' (by rw [hRepresentation7, h, div_zero])
  have hu0 : u ≠ 0 := fun h => hz' (by rw [hRepresentation7, h, zero_div])
  have h1 := hDvd _ u hu hu0 (Int.toNat_of_nonneg (hJointNonneg u hu hu0)).symm
  have h2 := hDvd _ s hs hs0 (Int.toNat_of_nonneg (hJointNonneg s hs hs0)).symm
  have h3 : P.order3 z = P.order3 u - P.order3 s := by rw [hRepresentation7, P.order_div9 hL.existence3 hu0 hs0]
  have h4 : (e + 1) ∣ P.order3 z := by
    rw [h3]
    exact dvd_sub h1 h2
  rw [hz] at h4
  have := Int.le_of_dvd one_pos h4
  omega

end Local

end ArithmeticCore.ValuedFunctionFields.curve2.LaurentExpansion2
