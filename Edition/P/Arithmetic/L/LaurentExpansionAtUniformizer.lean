/- Reading edition
Constructs truncated expansions in powers of a uniformizer with integral remainders and
shows uniqueness of coefficients, yielding the defining properties of Laurent coefficients
at a place.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace LaurentExpansion

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place5 k F)

private theorem ne_zero_of_order_eq_one3 {z : F} (hz : P.order3 z = 1) : z ≠ 0 := by
  rintro rfl
  rw [P.valuation_order_zero] at hz
  exact absurd hz (by norm_num)

private theorem upperTail_const_mul_zpow (hM : OrderMul) (hC : orderConstZero) {z : F} (hz : P.order3 z = 1) (c : k)
    {n i : ℤ} (hi : n ≤ i) : P.OrderAtLeast3 n (algebraMap k F c * z ^ i) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · refine Or.inr ?_
    rw [P.order_const_mul hM hC hc, P.order_zpow2 hM (ne_zero_of_order_eq_one3 P hz), hz, mul_one]
    exact hi

private theorem upperTail_zpow_mul (hM : OrderMul) {z g : F} (hz : P.order3 z = 1) (hg : P.OrderAtLeast3 0 g) {n N : ℤ}
    (hN : n ≤ N) : P.OrderAtLeast3 n (z ^ N * g) := by
  have h1 : P.OrderAtLeast3 N (z ^ N) :=
    Or.inr (by rw [P.order_zpow2 hM (ne_zero_of_order_eq_one3 P hz), hz, mul_one])
  exact P.bounded_mono232 hN (by simpa using P.bounded_mul67 hM h1 hg)

private theorem upperTail_truncated_expansion (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) {z g : F} (hz : P.order3 z = 1)
    (c : ℤ → k) (hg : P.OrderAtLeast3 0 g) {m N : ℤ} (hmN : m ≤ N) :
    P.OrderAtLeast3 m ((∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g) :=
  hA k F P m _ _ (P.bounded_sum27 hA _ m _ fun i hi =>
      upperTail_const_mul_zpow P hM hC hz (c i) (Finset.mem_Ico.mp hi).1)
    (upperTail_zpow_mul P hM hz hg hmN)

private theorem expansion_coeffs_eq_zero_of_eq_zero (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) {z g : F}
    (hz : P.order3 z = 1) (c : ℤ → k) (hg : P.OrderAtLeast3 0 g) (n : ℕ) :
    ∀ m N : ℤ, N - m = n →
      (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g = 0 →
      ∀ i ∈ Finset.Ico m N, c i = 0 := by
  have hBase81 := ne_zero_of_order_eq_one3 P hz
  induction n with
  | zero =>
    intro m N hn _ i hi
    rw [Finset.mem_Ico] at hi
    omega
  | succ n ih =>
    intro m N hn hsum
    have hmN : m < N := by omega
    rw [← Finset.insert_Ico_add_one_left_eq_Ico hmN, Finset.sum_insert (by simp),
      add_assoc] at hsum
    have hStep := upperTail_truncated_expansion P hM hA hC hz c hg (show m + 1 ≤ N by omega)
    have hcZero : c m = 0 := by
      by_contra hc
      have h1 := eq_neg_of_add_eq_zero_left hsum
      have h2 := P.bounded_neg7 hM hStep
      rw [← h1] at h2
      have hNonzero : algebraMap k F (c m) * z ^ m ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).mpr hc) (zpow_ne_zero _ hBase81)
      rw [P.upperTail_iff_of_ne_zero hNonzero, P.order_const_mul hM hC hc, P.order_zpow2 hM hBase81, hz] at h2
      omega
    rw [hcZero, map_zero, zero_mul, zero_add] at hsum
    intro i hi
    by_cases him : i = m
    · rw [him]
      exact hcZero
    · exact ih (m + 1) N (by omega) hsum i (by rw [Finset.mem_Ico] at hi ⊢; omega)

private theorem remainder_integral_and_expansion (hM : OrderMul) (hV : subValUpperTailOne) {z : F}
    (hz : P.order3 z = 1) (f : F) (n : ℕ) :
    P.OrderAtLeast3 0 (P.normalizedTail z f n) ∧
      f = (∑ i ∈ Finset.Ico (P.order3 f) (P.order3 f + n), algebraMap k F (P.laurentCoeff z i f) * z ^ i) +
        z ^ (P.order3 f + n) * P.normalizedTail z f n := by
  have hBase81 := ne_zero_of_order_eq_one3 P hz
  induction n with
  | zero =>
    have hr : P.normalizedTail z f 0 = f * z ^ (-P.order3 f) := rfl
    refine ⟨?_, ?_⟩
    · by_cases hf : f = 0
      · exact Or.inl (by rw [hr, hf, zero_mul])
      · refine Or.inr ?_
        rw [hr, hM k F P _ _ hf (zpow_ne_zero _ hBase81), P.order_zpow2 hM hBase81, hz]
        omega
    · rw [hr, Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, zpow_neg,
        mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hBase81), one_mul]
  | succ n ih =>
    obtain ⟨h0, hf⟩ := ih
    have hr : P.normalizedTail z f (n + 1) =
        (P.normalizedTail z f n - algebraMap k F (P.val (P.normalizedTail z f n))) / z := rfl
    have hCoeff25 : P.laurentCoeff z (P.order3 f + n) f = P.val (P.normalizedTail z f n) := by
      have hn : ¬P.order3 f + n < P.order3 f := by omega
      unfold Place5.laurentCoeff
      simp only [hn, ↓reduceIte]
      congr 2
      omega
    refine ⟨?_, ?_⟩
    · rw [hr, div_eq_mul_inv]
      have hi : P.OrderAtLeast3 (-1) z⁻¹ := Or.inr (by rw [P.valuation_order_inv hM hBase81, hz])
      simpa using P.bounded_mul67 hM (P.sub_val_upperTail hV h0) hi
    · rw [Nat.cast_succ, ← add_assoc,
        ← Finset.insert_Ico_right_eq_Ico_add_one (by omega : P.order3 f ≤ P.order3 f + n),
        Finset.sum_insert Finset.right_notMem_Ico, hCoeff25, hr, zpow_add_one₀ hBase81]
      conv_lhs => rw [hf]
      field_simp
      ring

private theorem exists_laurent_expansion (hM : OrderMul) (hV : subValUpperTailOne) {z f : F}
    (hz : P.order3 z = 1) (hf : f ≠ 0) {m : ℤ} (hm : m ≤ P.order3 f) (N : ℤ) :
    ∃ g, P.OrderAtLeast3 0 g ∧
      f = (∑ i ∈ Finset.Ico m N, algebraMap k F (P.laurentCoeff z i f) * z ^ i) + z ^ N * g := by
  have hBase81 := ne_zero_of_order_eq_one3 P hz
  have hLowZero : ∀ i < P.order3 f, P.laurentCoeff z i f = 0 := fun i hi => by
    unfold Place5.laurentCoeff
    simp only [hi, ↓reduceIte]
  by_cases hN : N ≤ P.order3 f
  · refine ⟨f * z ^ (-N), Or.inr ?_, ?_⟩
    · rw [hM k F P _ _ hf (zpow_ne_zero _ hBase81), P.order_zpow2 hM hBase81, hz]
      omega
    · rw [Finset.sum_eq_zero fun i hi => by
          rw [hLowZero i (by rw [Finset.mem_Ico] at hi; omega), map_zero, zero_mul],
        zero_add, zpow_neg, mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hBase81),
        one_mul]
  · obtain ⟨h0, hExpand30⟩ := remainder_integral_and_expansion P hM hV hz f (N - P.order3 f).toNat
    have hN' : P.order3 f + ((N - P.order3 f).toNat : ℤ) = N := by omega
    rw [hN'] at hExpand30
    refine ⟨_, h0, ?_⟩
    rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left hm) fun i hi hi' => by
      rw [hLowZero i (by rw [Finset.mem_Ico] at hi hi'; omega), map_zero, zero_mul]]
    exact hExpand30

private theorem remainder_zero (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hV : subValUpperTailOne) (z : F) (n : ℕ) :
    P.normalizedTail z 0 n = 0 := by
  induction n with
  | zero => exact zero_mul _
  | succ n ih =>
    have hr : P.normalizedTail z 0 (n + 1) =
        (P.normalizedTail z 0 n - algebraMap k F (P.val (P.normalizedTail z 0 n))) / z := rfl
    have hWitness : P.val (0 : F) = 0 := by
      simpa using P.valuation_algebraMap_eq_one3 hM hA hC hV (0 : k)
    rw [hr, ih, hWitness, map_zero, sub_zero, zero_div]

end LaurentExpansion

theorem laurent_expansion_properties2 : ExpansionCoeffStep := by
  intro hM hA hC _ hV _
  refine ⟨?_, ?_⟩
  · intro k F _ _ _ _ P z f hz hf
    refine ⟨fun i hi => by unfold Place5.laurentCoeff; simp only [hi, ↓reduceIte], ?_⟩
    unfold Place5.laurentCoeff
    simp only [lt_irrefl, ↓reduceIte, sub_self, Int.toNat_zero]
    intro hWitness
    have h0 := (LaurentExpansion.remainder_integral_and_expansion P hM hV hz f 0).1
    have h1 := P.sub_val_upperTail hV h0
    rw [hWitness, map_zero, sub_zero] at h1
    have hBase81 := LaurentExpansion.ne_zero_of_order_eq_one3 P hz
    have hr : P.normalizedTail z f 0 = f * z ^ (-P.order3 f) := rfl
    have hNonzero : P.normalizedTail z f 0 ≠ 0 := by
      rw [hr]
      exact mul_ne_zero hf (zpow_ne_zero _ hBase81)
    rw [P.upperTail_iff_of_ne_zero hNonzero, hr, hM k F P _ _ hf (zpow_ne_zero _ hBase81), P.order_zpow2 hM hBase81, hz] at h1
    omega
  · intro k F _ _ _ _ P z f g m N c hz hg hmN hf
    have hLowZero : ∀ i < P.order3 f, P.laurentCoeff z i f = 0 := fun i hi => by
      unfold Place5.laurentCoeff
      simp only [hi, ↓reduceIte]
    by_cases hfNe21 : f = 0
    · have hCoeff25 : ∀ i, P.laurentCoeff z i f = 0 := fun i => by
        unfold Place5.laurentCoeff
        split_ifs
        · rfl
        · rw [hfNe21, LaurentExpansion.remainder_zero P hM hA hC hV]
          simpa using P.valuation_algebraMap_eq_one3 hM hA hC hV (0 : k)
      have hsum := hf.symm.trans hfNe21
      refine ⟨fun i _ => hCoeff25 i, fun i hi => ?_⟩
      rw [hCoeff25 i, eq_comm]
      exact LaurentExpansion.expansion_coeffs_eq_zero_of_eq_zero P hM hA hC hz c hg (N - m).toNat m N
        (by omega) hsum i hi
    · have hPf : P.OrderAtLeast3 m f := by
        rw [hf]
        exact LaurentExpansion.upperTail_truncated_expansion P hM hA hC hz c hg hmN
      have hm : m ≤ P.order3 f := (P.upperTail_iff_of_ne_zero hfNe21).mp hPf
      refine ⟨fun i hi => hLowZero i (by omega), fun i hi => ?_⟩
      obtain ⟨g', hg', hExpand30⟩ := LaurentExpansion.exists_laurent_expansion P hM hV hz hfNe21 hm N
      have hdiff : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.laurentCoeff z j f - c j) * z ^ j) +
          z ^ N * (g' - g) = 0 := by
        have h : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.laurentCoeff z j f - c j) * z ^ j) +
            z ^ N * (g' - g) =
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (P.laurentCoeff z j f) * z ^ j) + z ^ N * g') -
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (c j) * z ^ j) + z ^ N * g) := by
          simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
          ring
        rw [h, ← hExpand30, ← hf, sub_self]
      exact sub_eq_zero.mp (LaurentExpansion.expansion_coeffs_eq_zero_of_eq_zero P hM hA hC hz _
        (P.bounded_sub8 hM hA hg' hg) (N - m).toNat m N (by omega) hdiff i hi)

end ArithmeticCore.ValuedFunctionFields
