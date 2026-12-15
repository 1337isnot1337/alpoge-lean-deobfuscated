/- Reading edition
Develops differential identities for four nonzero elements summing to zero and bounds
changes in associated expressions under permutations and approximate derivation shifts.
-/

import P.Arithmetic.V.ValuationSubringIntegralityLemmas

noncomputable section
namespace ArithmeticCore.QuadrilateralBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples

variable {K F : Type} [Field K] [Field F] [Algebra K F] (E : Derivation K F F) (u θ η : Fin 4 → F) (δ : F → F)
def logDerivDiff (i j : Fin 4) : F := logDeriv2 E (u i) - logDeriv2 E (u j)
def logDerivError (i j : Fin 4) : F := logDerivDiff E u i j - (θ i - θ j)
def normalizedRatio (i : Fin 4) : F := -u i / u 3
def alternatingLogDeriv : F := logDerivDiff E u 0 3 - logDerivDiff E u 1 3 + logDerivDiff E u 2 3
def wronskian6 (x y : F) : F := x * E y - y * E x
def correctedDeltaDiff (i j : Fin 4) : F := η i - η j + δ (logDerivError E u θ i j)
def logDerivWronskian : F := wronskian6 E (logDerivDiff E u 1 3) (logDerivDiff E u 2 3)
def alternatingWronskianCombination : F := δ (alternatingLogDeriv E u) * logDerivWronskian E u - correctedDeltaDiff E u θ η δ 1 3 * wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 2 3) +
  correctedDeltaDiff E u θ η δ 2 3 * wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 1 3)
def mixedLogDet : F := logDerivDiff E u 1 3 * correctedDeltaDiff E u θ η δ 2 3 - logDerivDiff E u 2 3 * correctedDeltaDiff E u θ η δ 1 3
def correctedLogDeriv (i : Fin 4) : F := δ (normalizedRatio u i) / normalizedRatio u i - mixedLogDet E u θ η δ / logDerivWronskian E u * logDerivDiff E u i 3
def yLow : F := alternatingWronskianCombination E u θ η δ + logDerivWronskian E u * alternatingLogDeriv E u * correctedLogDeriv E u θ η δ 0 / 7
def mixedLogDerivDet : F := δ (normalizedRatio u 0) / normalizedRatio u 0 * logDerivDiff E u 1 3 - δ (normalizedRatio u 1) / normalizedRatio u 1 * logDerivDiff E u 0 3
def cubicWronskian : F := wronskian6 E (logDerivDiff E u 1 3) (logDerivDiff E u 0 3) + logDerivDiff E u 0 3 * logDerivDiff E u 1 3 * (logDerivDiff E u 0 3 - logDerivDiff E u 1 3)
def correctedDifferentialForm : F := cubicWronskian E u - 6 / 7 * logDerivDiff E u 1 3 * logDerivError E u θ 0 3 ^ 2
def normalizedRatioWeight : F := normalizedRatio u 0 * normalizedRatio u 1 / normalizedRatio u 2 ^ 3
def permutePairs {α : Type} (m : Fin 4) (x : Fin 4 → α) : Fin 4 → α :=
  ![x, ![x 1, x 0, x 3, x 2], ![x 2, x 3, x 0, x 1], ![x 3, x 2, x 1, x 0]] m
structure Datum2 : Prop where
  sum : u 0 + u 1 + u 2 + u 3 = 0
  ne : ∀ i, u i ≠ 0
  labelVector : θ 0 + θ 2 = θ 1 + θ 3
  deltaLabelVector : η 0 + η 2 = η 1 + η 3
  constants5 : ∀ i, E (θ i) = 0
variable {E u θ η δ} {w : Valuation F Γ}
theorem fin_four_elim {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (i : Fin 4) : P i := by
  fin_cases i
  exacts [a, b, c, d]
theorem forall_permuted_of_forall {α : Type} {P : α → Prop} {x : Fin 4 → α} (h : ∀ i, P (x i)) : ∀ m i, P (permutePairs m x i) :=
  fin_four_elim h (fin_four_elim (h 1) (h 0) (h 3) (h 2)) (fin_four_elim (h 2) (h 3) (h 0) (h 1)) (fin_four_elim (h 3) (h 2) (h 1) (h 0))
theorem permute_apply_eq_index {α : Type} (x : Fin 4 → α) (m i : Fin 4) : permutePairs m x i = x (permutePairs m id i) := by
  fin_cases m <;> fin_cases i <;> rfl
theorem permute_index_ne_of_ne : ∀ m i j : Fin 4, i ≠ j → permutePairs m id i ≠ permutePairs m id j := by decide
theorem permute_index_zero : ∀ m : Fin 4, permutePairs m id 0 = m := by decide
namespace Datum2
variable (h : Datum2 E u θ η)
include h
theorem permutePairs (m : Fin 4) : Datum2 E (permutePairs m u) (permutePairs m θ) (permutePairs m η) := by
  refine ⟨?_, forall_permuted_of_forall (P := (· ≠ 0)) h.ne m, ?_, ?_, forall_permuted_of_forall (P := fun x => E x = 0) h.constants5 m⟩ <;> fin_cases m <;>
    simp [QuadrilateralBound.permutePairs] <;>
    first | linear_combination h.sum | linear_combination h.labelVector | linear_combination -h.labelVector | linear_combination h.deltaLabelVector | linear_combination -h.deltaLabelVector
theorem normalized_ratio_properties (i : Fin 4) : normalizedRatio u i ≠ 0 := div_ne_zero (neg_ne_zero.2 (h.ne i)) (h.ne 3)
theorem log_deriv_normalized_ratio (i : Fin 4) : logDeriv2 E (normalizedRatio u i) = logDerivDiff E u i 3 := by
  rw [normalizedRatio, log_deriv_div10 (neg_ne_zero.2 (h.ne i)) (h.ne 3), map_neg, neg_div_neg_eq]; rfl
theorem hRankEq (i : Fin 4) : E (normalizedRatio u i) = normalizedRatio u i * logDerivDiff E u i 3 := by rw [← h.log_deriv_normalized_ratio, logDeriv2, mul_div_cancel₀ _ (h.normalized_ratio_properties i)]
theorem deriv_eq_mul_log_deriv (i : Fin 4) : E (u i) = u i * logDeriv2 E (u i) := by rw [logDeriv2, mul_div_cancel₀ _ (h.ne i)]
theorem normalized_ratio_sum_eq_one : normalizedRatio u 0 + normalizedRatio u 1 + normalizedRatio u 2 = 1 := by
  have := h.ne 3
  simp only [normalizedRatio]; field_simp; linear_combination -h.sum
theorem weighted_log_deriv_sum_eq_zero : normalizedRatio u 0 * logDerivDiff E u 0 3 + normalizedRatio u 1 * logDerivDiff E u 1 3 + normalizedRatio u 2 * logDerivDiff E u 2 3 = 0 := by
  simpa only [map_add, h.hRankEq, Derivation.map_one_eq_zero] using congrArg E h.normalized_ratio_sum_eq_one
theorem weighted_second_deriv_sum_eq_zero : normalizedRatio u 0 * (E (logDerivDiff E u 0 3) + logDerivDiff E u 0 3 ^ 2) + normalizedRatio u 1 * (E (logDerivDiff E u 1 3) + logDerivDiff E u 1 3 ^ 2) +
    normalizedRatio u 2 * (E (logDerivDiff E u 2 3) + logDerivDiff E u 2 3 ^ 2) = 0 := by
  have := congrArg E h.weighted_log_deriv_sum_eq_zero
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.hRankEq, map_zero] at this
  linear_combination this
theorem deriv_log_deriv_error (i j : Fin 4) : E (logDerivError E u θ i j) = E (logDerivDiff E u i j) := by
  rw [logDerivError, map_sub, map_sub E (θ i), h.constants5, h.constants5, sub_zero, sub_zero]
theorem error_zero_three_decomposition : logDerivError E u θ 0 3 = alternatingLogDeriv E u + logDerivError E u θ 1 3 - logDerivError E u θ 2 3 := by
  simp only [logDerivError, alternatingLogDeriv]; linear_combination -h.labelVector
theorem weighted_wronskian_pow_four_invariant (m : Fin 4) : normalizedRatioWeight (QuadrilateralBound.permutePairs m u) * cubicWronskian E (QuadrilateralBound.permutePairs m u) ^ 4 = normalizedRatioWeight u * cubicWronskian E u ^ 4 := by
  have a1 := congrArg E h.sum
  simp only [map_add, h.deriv_eq_mul_log_deriv, map_zero] at a1
  have a2 := congrArg E a1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.deriv_eq_mul_log_deriv, map_zero] at a2
  have key : ∀ i j : Fin 4, ∑ k, u k * ((logDeriv2 E (u i) * (logDeriv2 E (u j) ^ 2 + E (logDeriv2 E (u j))) -
      logDeriv2 E (u j) * (logDeriv2 E (u i) ^ 2 + E (logDeriv2 E (u i)))) + (logDeriv2 E (u i) ^ 2 + E (logDeriv2 E (u i)) -
      (logDeriv2 E (u j) ^ 2 + E (logDeriv2 E (u j)))) * logDeriv2 E (u k) + (logDeriv2 E (u j) - logDeriv2 E (u i)) * (logDeriv2 E (u k) ^ 2 + E (logDeriv2 E (u k)))) = 0 :=
    fun i j => by
      rw [Fin.sum_univ_four]
      linear_combination (logDeriv2 E (u i) * (logDeriv2 E (u j) ^ 2 + E (logDeriv2 E (u j))) -
        logDeriv2 E (u j) * (logDeriv2 E (u i) ^ 2 + E (logDeriv2 E (u i)))) * h.sum + (logDeriv2 E (u i) ^ 2 + E (logDeriv2 E (u i)) -
        (logDeriv2 E (u j) ^ 2 + E (logDeriv2 E (u j)))) * a1 + (logDeriv2 E (u j) - logDeriv2 E (u i)) * a2
  simp only [Fin.sum_univ_four] at key
  have e : cubicWronskian E (QuadrilateralBound.permutePairs m u) = QuadrilateralBound.permutePairs m u 2 * cubicWronskian E u / u 2 := by
    rw [eq_div_iff (h.ne 2)]
    revert m
    refine fin_four_elim ?_ ?_ ?_ ?_ <;> simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, cubicWronskian, wronskian6, logDerivDiff, map_sub]
    · ring
    · linear_combination key 0 1
    · linear_combination key 1 3
    · linear_combination -key 0 3
  have := h.ne 0; have := h.ne 1; have := h.ne 2; have := h.ne 3
  refine (congrArg (fun z => normalizedRatioWeight (QuadrilateralBound.permutePairs m u) * z ^ 4) e).trans ?_
  clear e
  revert m
  refine fin_four_elim ?_ ?_ ?_ ?_ <;> simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, normalizedRatioWeight, normalizedRatio] <;> field_simp
end Datum2

theorem delta_zero4 (h : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by simpa using h.add 0 0
theorem exists_add_error_mul_two (h : IsApproximateDerivation2 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x + y) = δ x + δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := exists_mul_of_valuation_le (x := δ (x + y) - δ x - δ y) (y := 2 * z) ((h.add x y).trans (by
    rw [map_mul, Nat.cast_ofNat]; exact mul_le_mul' le_rfl (max_le a b)))
  exact ⟨r, hr, by linear_combination e⟩
theorem sub_error_mem_two_mul (h : IsApproximateDerivation2 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x - y) = δ x - δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := exists_add_error_mul_two h (w.map_sub_le a b) b
  rw [sub_add_cancel] at e
  exact ⟨-r, neg_mem hr, by linear_combination -e⟩
theorem neg_error_mem_two_mul (h : IsApproximateDerivation2 2 w δ) {y z : F} (b : w y ≤ w z) : ∃ r ∈ w.valuationSubring, δ (-y) = -δ y + 2 * z * r := by
  simpa [delta_zero4 h] using sub_error_mem_two_mul h (x := 0) (by simp) b
theorem mul_error_mem_two_mul (h : IsApproximateDerivation2 2 w δ) (x y : F) : ∃ r ∈ w.valuationSubring, δ (x * y) = x * δ y + y * δ x + 2 * (x * y) * r := by
  obtain ⟨r, hr, e⟩ := exists_mul_of_valuation_le (x := δ (x * y) - x * δ y - y * δ x) (y := 2 * (x * y)) ((h.mul x y).trans_eq (by
    rw [map_mul, map_mul, Nat.cast_ofNat]))
  exact ⟨r, hr, by linear_combination e⟩
theorem valuation_eq_one_of_sub_le_two (h2 : w 2 < 1) {x y : F} (a : w y = 1) (b : w (x - y) ≤ w 2) : w x = 1 :=
  (w.map_eq_of_sub_lt ((b.trans_lt h2).trans_eq a.symm)).trans a

variable (E u θ η w) in
structure CoordinateFamily (x : F) : Prop extends Datum2 E u θ η where
  two : w 2 < 1
  xMem2 : x ∈ w.valuationSubring
  valFirstEq : w (normalizedRatio u 0) = w (x ^ 28)
  g1 : w (normalizedRatio u 1) = 1
  g2 : w (normalizedRatio u 2) = 1
  un : ∀ i j, i ≠ j → w (θ i - θ j) = 1
  p1 : w (logDerivError E u θ 1 3) ≤ w 2
  p2 : w (logDerivError E u θ 2 3) ≤ w 2
  hGaussDerivLe : w (x ^ 4 * alternatingLogDeriv E u) ≤ w 2
namespace CoordinateFamily
variable [CharZero F] {x : F} (h : CoordinateFamily E u θ η w x)
include h
omit [CharZero F] in
theorem inv_seven_mem_valuation_subring : (7 : F)⁻¹ ∈ w.valuationSubring :=
  inv_mem_valuation_subring_of_eq_one (valuation_eq_one_of_sub_le_two h.two w.map_one (valuation_le_of_eq_mul_mem (r := 3) (ofNat_mem _ _) (by norm_num)))
omit [CharZero F] in
theorem valuation_first_log_deriv_diff_eq_one : w (logDerivDiff E u 1 3) = 1 := valuation_eq_one_of_sub_le_two h.two (h.un 1 3 (by decide)) h.p1
omit [CharZero F] in
theorem valuation_second_log_deriv_diff_eq_one : w (logDerivDiff E u 2 3) = 1 := valuation_eq_one_of_sub_le_two h.two (h.un 2 3 (by decide)) h.p2
omit [CharZero F] in
theorem valuation_pow_mul_log_deriv_error_le_two : w (x ^ 4 * logDerivError E u θ 0 3) ≤ w 2 := by
  rw [h.toDatum2.error_zero_three_decomposition, mul_sub, mul_add]
  exact w.map_sub_le (w.map_add_le h.hGaussDerivLe ((valuation_le_of_eq_mul_mem (pow_mem h.xMem2 4) (mul_comm _ _)).trans h.p1))
    ((valuation_le_of_eq_mul_mem (pow_mem h.xMem2 4) (mul_comm _ _)).trans h.p2)
variable (hz : w (x ^ 7 * correctedDifferentialForm E u θ) ≤ w 8)
include hz
theorem valuation_wronskian_error_le_two : w (logDerivWronskian E u - -(logDerivDiff E u 1 3 * logDerivDiff E u 2 3 * (logDerivDiff E u 2 3 - logDerivDiff E u 1 3))) ≤ w 2 := by
  obtain ⟨r, hr, e1⟩ := exists_mul_of_valuation_le h.valFirstEq.le
  obtain ⟨s, hs, e2⟩ := exists_mul_of_valuation_le h.valuation_pow_mul_log_deriv_error_le_two
  obtain ⟨t, ht, hValFactor⟩ := exists_mul_of_valuation_le hz
  have := h.xMem2; have := h.inv_seven_mem_valuation_subring
  have hEntryOneMem : logDerivDiff E u 1 3 ∈ w.valuationSubring := h.valuation_first_log_deriv_diff_eq_one.le
  · rw [← one_mul (w _), ← h.g2, ← map_mul]
    refine valuation_le_of_eq_mul_mem (r := -(r * (4 * x ^ 21 * t + 12 * 7⁻¹ * logDerivDiff E u 1 3 * x ^ 20 * s ^ 2))) (by vr) ?_
    simp only [correctedDifferentialForm, cubicWronskian, logDerivWronskian, wronskian6] at hValFactor ⊢
    linear_combination logDerivDiff E u 1 3 * h.toDatum2.weighted_second_deriv_sum_eq_zero - (E (logDerivDiff E u 1 3) + logDerivDiff E u 1 3 ^ 2) * h.toDatum2.weighted_log_deriv_sum_eq_zero -
      (logDerivDiff E u 1 3 * E (logDerivDiff E u 0 3) - logDerivDiff E u 0 3 * E (logDerivDiff E u 1 3) + logDerivDiff E u 0 3 * logDerivDiff E u 1 3 * (logDerivDiff E u 0 3 - logDerivDiff E u 1 3)) * e1 -
      r * x ^ 21 * hValFactor - r * x ^ 20 * (6 / 7 * logDerivDiff E u 1 3) * (x ^ 4 * logDerivError E u θ 0 3 + 2 * s) * e2
theorem valuation_log_deriv_wronskian_eq_one : w (logDerivWronskian E u) = 1 := valuation_eq_one_of_sub_le_two h.two (by
  rw [Valuation.map_neg, map_mul, map_mul, h.valuation_first_log_deriv_diff_eq_one, h.valuation_second_log_deriv_diff_eq_one, valuation_eq_one_of_sub_le_two h.two (h.un 2 1 (by decide))
    ((congrArg w (by simp only [logDerivError]; ring)).trans_le (w.map_sub_le h.p2 h.p1)), one_mul, one_mul]) (h.valuation_wronskian_error_le_two hz)
theorem scaled_corrected_wronskians_mem : x ^ 7 * (wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 1 3) - logDerivDiff E u 1 3 * alternatingLogDeriv E u * logDerivDiff E u 0 3 / 7) ∈ w.valuationSubring ∧
    x ^ 7 * (wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 2 3) - logDerivDiff E u 2 3 * alternatingLogDeriv E u * logDerivDiff E u 0 3 / 7) ∈ w.valuationSubring := by
  have := h.xMem2; have := h.inv_seven_mem_valuation_subring; have := inv_mem_valuation_subring_of_eq_one h.valuation_first_log_deriv_diff_eq_one
  have hEntryOneMem : logDerivDiff E u 1 3 ∈ w.valuationSubring := h.valuation_first_log_deriv_diff_eq_one.le
  have hEntryTwoMem : logDerivDiff E u 2 3 ∈ w.valuationSubring := h.valuation_second_log_deriv_diff_eq_one.le
  have hRelMem : logDerivWronskian E u ∈ w.valuationSubring := (h.valuation_log_deriv_wronskian_eq_one hz).le
  have hMem : x ^ 7 * correctedDifferentialForm E u θ ∈ w.valuationSubring := hz.trans (show (8 : F) ∈ w.valuationSubring by vr)
  have hDerivMem32 : x ^ 4 * alternatingLogDeriv E u ∈ w.valuationSubring := h.hGaussDerivLe.trans h.two.le
  have hDiffMem : θ 0 - θ 3 ∈ w.valuationSubring := (h.un 0 3 (by decide)).le
  have a0 : logDerivDiff E u 1 3 ≠ 0 := fun z => by simpa [z] using h.valuation_first_log_deriv_diff_eq_one
  have c1 : x ^ 7 * (wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 1 3) - logDerivDiff E u 1 3 * alternatingLogDeriv E u * logDerivDiff E u 0 3 / 7) ∈ w.valuationSubring := by
    rw [show x ^ 7 * (wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 1 3) - logDerivDiff E u 1 3 * alternatingLogDeriv E u * logDerivDiff E u 0 3 / 7) = -(x ^ 7 * correctedDifferentialForm E u θ) -
      x ^ 7 * logDerivWronskian E u - logDerivDiff E u 1 3 * 7⁻¹ * x ^ 3 * ((6 * logDerivDiff E u 1 3 + logDerivDiff E u 2 3 - 12 * (θ 0 - θ 3)) *
        (x ^ 4 * alternatingLogDeriv E u + x ^ 4 * (logDerivDiff E u 1 3 - logDerivDiff E u 2 3)) + 6 * x ^ 4 * (θ 0 - θ 3) ^ 2) by
      simp only [correctedDifferentialForm, cubicWronskian, logDerivWronskian, wronskian6, alternatingLogDeriv, logDerivError, map_add, map_sub]; ring]
    vr
  refine ⟨c1, ?_⟩
  rw [show x ^ 7 * (wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 2 3) - logDerivDiff E u 2 3 * alternatingLogDeriv E u * logDerivDiff E u 0 3 / 7) = (logDerivDiff E u 1 3)⁻¹ *
    (logDerivDiff E u 2 3 * (x ^ 7 * (wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 1 3) - logDerivDiff E u 1 3 * alternatingLogDeriv E u * logDerivDiff E u 0 3 / 7)) +
      x ^ 3 * (x ^ 4 * alternatingLogDeriv E u) * logDerivWronskian E u) by simp only [logDerivWronskian, wronskian6]; field_simp; ring]
  vr
theorem shift {δ' : F → F} {φ : F} (hc : ∀ g, w (δ' g - δ g - φ * E g) ≤ w 2 * w g) :
    w (correctedLogDeriv E u θ η δ' 1 - correctedLogDeriv E u θ η δ 1) ≤ w 2 ∧ w (x ^ 7 * (yLow E u θ η δ' - yLow E u θ η δ)) ≤ w 4 ∧
      (x = 1 → w (alternatingWronskianCombination E u θ η δ' - alternatingWronskianCombination E u θ η δ) ≤ w 4) ∧ w (mixedLogDerivDet E u δ' - mixedLogDerivDet E u δ) ≤ w 2 * max 1 (w (logDerivDiff E u 0 3)) := by
  have f : ∀ g, ∃ r ∈ w.valuationSubring, δ' g = δ g + φ * E g + 2 * g * r := fun g => by
    obtain ⟨r, hr, e⟩ := exists_mul_of_valuation_le ((hc g).trans_eq (map_mul w _ _).symm)
    exact ⟨r, hr, by linear_combination e⟩
  obtain ⟨normalized_ratio_sum_eq_one, _, e0⟩ := f (alternatingLogDeriv E u)
  obtain ⟨r1, _, e1⟩ := f (logDerivError E u θ 1 3)
  obtain ⟨r2, _, e2⟩ := f (logDerivError E u θ 2 3)
  obtain ⟨firstWitness2, _, hValFactor⟩ := f (normalizedRatio u 0)
  obtain ⟨secondWitness, _, hSecondEq7⟩ := f (normalizedRatio u 1)
  obtain ⟨s1, _, f1⟩ := exists_mul_of_valuation_le h.p1
  obtain ⟨s2, _, f2⟩ := exists_mul_of_valuation_le h.p2
  obtain ⟨s0, _, hS0Mem⟩ := exists_mul_of_valuation_le h.hGaussDerivLe
  obtain ⟨n1, hDecay8⟩ := h.scaled_corrected_wronskians_mem hz
  have := h.xMem2; have := h.inv_seven_mem_valuation_subring; have := inv_mem_valuation_subring_of_eq_one (h.valuation_log_deriv_wronskian_eq_one hz)
  have hEntryOneMem : logDerivDiff E u 1 3 ∈ w.valuationSubring := h.valuation_first_log_deriv_diff_eq_one.le
  have hEntryTwoMem : logDerivDiff E u 2 3 ∈ w.valuationSubring := h.valuation_second_log_deriv_diff_eq_one.le
  have hRelMem : logDerivWronskian E u ∈ w.valuationSubring := (h.valuation_log_deriv_wronskian_eq_one hz).le
  have M0 : logDerivWronskian E u ≠ 0 := fun z => by simpa [z] using h.valuation_log_deriv_wronskian_eq_one hz
  rw [h.toDatum2.deriv_log_deriv_error] at e1 e2
  have d1 : correctedDeltaDiff E u θ η δ' 1 3 = correctedDeltaDiff E u θ η δ 1 3 + φ * E (logDerivDiff E u 1 3) + 4 * s1 * r1 := by
    simp only [correctedDeltaDiff]; linear_combination e1 + 2 * r1 * f1
  have d2 : correctedDeltaDiff E u θ η δ' 2 3 = correctedDeltaDiff E u θ η δ 2 3 + φ * E (logDerivDiff E u 2 3) + 4 * s2 * r2 := by
    simp only [correctedDeltaDiff]; linear_combination e2 + 2 * r2 * f2
  have d3 : ∀ {i r}, δ' (normalizedRatio u i) = δ (normalizedRatio u i) + φ * E (normalizedRatio u i) + 2 * normalizedRatio u i * r →
      δ' (normalizedRatio u i) / normalizedRatio u i = δ (normalizedRatio u i) / normalizedRatio u i + φ * logDerivDiff E u i 3 + 2 * r := fun {i r} e => by
    have := h.toDatum2.normalized_ratio_properties i
    rw [e, h.toDatum2.hRankEq]; field_simp
  have hQuotientEq : mixedLogDet E u θ η δ' / logDerivWronskian E u = mixedLogDet E u θ η δ / logDerivWronskian E u + φ +
      4 * (logDerivDiff E u 1 3 * s2 * r2 - logDerivDiff E u 2 3 * s1 * r1) * (logDerivWronskian E u)⁻¹ := by
    field_simp
    simp only [mixedLogDet, d1, d2, logDerivWronskian, wronskian6]; ring
  have hCorrectionEq : alternatingWronskianCombination E u θ η δ' = alternatingWronskianCombination E u θ η δ + 2 * alternatingLogDeriv E u * normalized_ratio_sum_eq_one * logDerivWronskian E u - 4 * s1 * r1 * wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 2 3) +
      4 * s2 * r2 * wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 1 3) := by simp only [alternatingWronskianCombination, e0, d1, d2, logDerivWronskian, wronskian6]; ring
  refine ⟨valuation_le_of_eq_mul_mem (r := secondWitness - 2 * (logDerivDiff E u 1 3 * s2 * r2 - logDerivDiff E u 2 3 * s1 * r1) * (logDerivWronskian E u)⁻¹ * logDerivDiff E u 1 3) (by vr)
    (by simp only [correctedLogDeriv, d3 hSecondEq7, hQuotientEq]; ring), valuation_le_of_eq_mul_mem (r := x ^ 3 * s0 * logDerivWronskian E u * (normalized_ratio_sum_eq_one + firstWitness2 * 7⁻¹) - s1 * r1 *
      (x ^ 7 * (wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 2 3) - logDerivDiff E u 2 3 * alternatingLogDeriv E u * logDerivDiff E u 0 3 / 7)) + s2 * r2 *
      (x ^ 7 * (wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 1 3) - logDerivDiff E u 1 3 * alternatingLogDeriv E u * logDerivDiff E u 0 3 / 7))) (by vr) ?_, ?_, ?_⟩
  · simp only [yLow, correctedLogDeriv, d3 hValFactor, hQuotientEq, hCorrectionEq]
    linear_combination 2 * x ^ 3 * logDerivWronskian E u * (normalized_ratio_sum_eq_one + firstWitness2 * 7⁻¹) * hS0Mem - 4 / 7 * x ^ 7 * alternatingLogDeriv E u * logDerivDiff E u 0 3 *
      (logDerivDiff E u 1 3 * s2 * r2 - logDerivDiff E u 2 3 * s1 * r1) * mul_inv_cancel₀ M0
  · rintro rfl
    refine valuation_le_of_eq_mul_mem (r := s0 * normalized_ratio_sum_eq_one * logDerivWronskian E u - s1 * r1 *
      (1 ^ 7 * (wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 2 3) - logDerivDiff E u 2 3 * alternatingLogDeriv E u * logDerivDiff E u 0 3 / 7)) + s2 * r2 *
      (1 ^ 7 * (wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 1 3) - logDerivDiff E u 1 3 * alternatingLogDeriv E u * logDerivDiff E u 0 3 / 7)) + 7⁻¹ * (2 * s0) *
      (2 * s0 + logDerivDiff E u 1 3 - logDerivDiff E u 2 3) * (logDerivDiff E u 1 3 * s2 * r2 - logDerivDiff E u 2 3 * s1 * r1)) (by vr) ?_
    rw [hCorrectionEq, ← hS0Mem]
    have : logDerivDiff E u 0 3 = alternatingLogDeriv E u + logDerivDiff E u 1 3 - logDerivDiff E u 2 3 := by rw [alternatingLogDeriv]; ring
    linear_combination 2 * normalized_ratio_sum_eq_one * logDerivWronskian E u * hS0Mem + 4 / 7 * alternatingLogDeriv E u * (logDerivDiff E u 1 3 * s2 * r2 - logDerivDiff E u 2 3 * s1 * r1) * this
  · rw [show mixedLogDerivDet E u δ' - mixedLogDerivDet E u δ = 2 * (firstWitness2 * logDerivDiff E u 1 3 - logDerivDiff E u 0 3 * secondWitness) by simp only [mixedLogDerivDet, d3 hValFactor, d3 hSecondEq7]; ring, map_mul]
    exact mul_le_mul' le_rfl (w.map_sub_le (le_max_of_le_left (show _ ∈ w.valuationSubring by vr))
      (le_max_of_le_right (valuation_le_of_eq_mul_mem (by assumption) rfl)))
end CoordinateFamily
theorem CoordinateFamily.permuted_delta_det_sub_le_four [CharZero F] (h : CoordinateFamily E u θ η w 1) (hz : w (1 ^ 7 * correctedDifferentialForm E u θ) ≤ w 8) (ap : IsApproximateDerivation2 2 w δ) (m : Fin 4) :
    w (alternatingWronskianCombination E (permutePairs m u) (permutePairs m θ) (permutePairs m η) δ - alternatingWronskianCombination E u θ η δ) ≤ w 4 := by
  have hGaussDerivLe : w (alternatingLogDeriv E u) ≤ w 2 := by simpa using h.hGaussDerivLe
  have := h.inv_seven_mem_valuation_subring
  have hEntryOneMem : logDerivDiff E u 1 3 ∈ w.valuationSubring := h.valuation_first_log_deriv_diff_eq_one.le
  have hEntryTwoMem : logDerivDiff E u 2 3 ∈ w.valuationSubring := h.valuation_second_log_deriv_diff_eq_one.le
  have hRelMem : logDerivWronskian E u ∈ w.valuationSubring := (h.valuation_log_deriv_wronskian_eq_one hz).le
  have hDerivMem32 : alternatingLogDeriv E u ∈ w.valuationSubring := hGaussDerivLe.trans h.two.le
  have n : ∀ {y}, y ∈ w.valuationSubring → 1 ^ 7 * (wronskian6 E (alternatingLogDeriv E u) y - y * alternatingLogDeriv E u * logDerivDiff E u 0 3 / 7) ∈ w.valuationSubring →
      wronskian6 E (alternatingLogDeriv E u) y ∈ w.valuationSubring := fun {y} a b => by
    have : y * alternatingLogDeriv E u * (alternatingLogDeriv E u + logDerivDiff E u 1 3 - logDerivDiff E u 2 3) * 7⁻¹ ∈ w.valuationSubring := by vr
    convert add_mem b this using 1
    simp only [alternatingLogDeriv]; ring
  have n1 := n hEntryOneMem (h.scaled_corrected_wronskians_mem hz).1
  have hDecay8 := n hEntryTwoMem (h.scaled_corrected_wronskians_mem hz).2
  have hSubLe := w.map_sub_le hGaussDerivLe h.p2
  have hAddLe := w.map_add_le hSubLe h.p1
  have hSubLe2 := w.map_sub_le hAddLe h.p2
  obtain ⟨r1, _, e1⟩ := sub_error_mem_two_mul ap hGaussDerivLe h.p2
  obtain ⟨r2, _, e2⟩ := exists_add_error_mul_two ap hSubLe h.p1
  obtain ⟨firstWitness2, _, hValFactor⟩ := sub_error_mem_two_mul ap hAddLe h.p2
  obtain ⟨secondWitness, _, hSecondEq7⟩ := neg_error_mem_two_mul ap hGaussDerivLe
  obtain ⟨errP1, _, hErrP1⟩ := neg_error_mem_two_mul ap h.p1
  obtain ⟨errP2, _, hErrP2⟩ := neg_error_mem_two_mul ap h.p2
  obtain ⟨errP3, _, hErrP3⟩ := neg_error_mem_two_mul ap hSubLe
  obtain ⟨errP4, _, hErrP4⟩ := neg_error_mem_two_mul ap hSubLe2
  have labelVector := h.labelVector
  have deltaLabelVector : η 0 = η 1 + η 3 - η 2 := by linear_combination h.deltaLabelVector
  have key : ∀ (m : Fin 4) (g p q r : F), r ∈ w.valuationSubring → alternatingLogDeriv E (permutePairs m u) = g → logDerivError E (permutePairs m u) (permutePairs m θ) 1 3 = p →
      logDerivError E (permutePairs m u) (permutePairs m θ) 2 3 = q → δ g * logDerivWronskian E (permutePairs m u) - (permutePairs m η 1 - permutePairs m η 3 + δ p) * wronskian6 E g (logDerivDiff E (permutePairs m u) 2 3) +
        (permutePairs m η 2 - permutePairs m η 3 + δ q) * wronskian6 E g (logDerivDiff E (permutePairs m u) 1 3) - alternatingWronskianCombination E u θ η δ = 4 * r →
      w (alternatingWronskianCombination E (permutePairs m u) (permutePairs m θ) (permutePairs m η) δ - alternatingWronskianCombination E u θ η δ) ≤ w 4 := by
    rintro m _ _ _ r hr rfl rfl rfl e
    exact valuation_le_of_eq_mul_mem hr e
  revert m
  refine fin_four_elim (by simp [permutePairs]) ?_ ?_ ?_
  · refine key 1 (-alternatingLogDeriv E u) (alternatingLogDeriv E u - logDerivError E u θ 2 3 + logDerivError E u θ 1 3 - logDerivError E u θ 2 3) (-logDerivError E u θ 2 3)
      (-(secondWitness * (logDerivWronskian E u + wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 2 3))) - (r1 + r2 + firstWitness2) * wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 2 3) -
        errP2 * (wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 1 3) - 2 * wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 2 3))) (by vr)
      (by simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, alternatingLogDeriv, logDerivDiff]; ring) (by simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, alternatingLogDeriv, logDerivError, logDerivDiff]; linear_combination -labelVector) (by simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, logDerivError, logDerivDiff]; ring) ?_
    rw [hSecondEq7, hValFactor, e2, e1, hErrP2, alternatingWronskianCombination, correctedDeltaDiff, correctedDeltaDiff]
    generalize δ (alternatingLogDeriv E u) = d0, δ (logDerivError E u θ 1 3) = d1, δ (logDerivError E u θ 2 3) = d2
    simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, logDerivWronskian, wronskian6, alternatingLogDeriv, logDerivDiff, deltaLabelVector, map_sub, map_add, map_neg]; ring
  · refine key 2 (alternatingLogDeriv E u) (-logDerivError E u θ 1 3) (alternatingLogDeriv E u - logDerivError E u θ 2 3)
      (errP1 * wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 2 3) - r1 * wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 1 3)) (by vr)
      (by simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, alternatingLogDeriv, logDerivDiff]; ring) (by simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, logDerivError, logDerivDiff]; ring) (by simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, alternatingLogDeriv, logDerivError, logDerivDiff]; linear_combination -labelVector) ?_
    rw [hErrP1, e1, alternatingWronskianCombination, correctedDeltaDiff, correctedDeltaDiff]
    generalize δ (alternatingLogDeriv E u) = d0, δ (logDerivError E u θ 1 3) = d1, δ (logDerivError E u θ 2 3) = d2
    simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, logDerivWronskian, wronskian6, alternatingLogDeriv, logDerivDiff, deltaLabelVector, map_sub, map_add, map_neg]; ring
  · refine key 3 (-alternatingLogDeriv E u) (-(alternatingLogDeriv E u - logDerivError E u θ 2 3 + logDerivError E u θ 1 3 - logDerivError E u θ 2 3)) (-(alternatingLogDeriv E u - logDerivError E u θ 2 3))
      (secondWitness * (wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 2 3) - wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 1 3) - logDerivWronskian E u) +
        (errP4 - r1 - r2 - firstWitness2) * wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 2 3) +
        (errP3 - r1) * (wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 1 3) - 2 * wronskian6 E (alternatingLogDeriv E u) (logDerivDiff E u 2 3))) (by vr)
      (by simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, alternatingLogDeriv, logDerivDiff]; ring) (by simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, alternatingLogDeriv, logDerivError, logDerivDiff]; linear_combination labelVector)
      (by simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, alternatingLogDeriv, logDerivError, logDerivDiff]; linear_combination labelVector) ?_
    rw [hSecondEq7, hErrP4, hErrP3, hValFactor, e2, e1, alternatingWronskianCombination, correctedDeltaDiff, correctedDeltaDiff]
    generalize δ (alternatingLogDeriv E u) = d0, δ (logDerivError E u θ 1 3) = d1, δ (logDerivError E u θ 2 3) = d2
    simp only [QuadrilateralBound.permutePairs, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, logDerivWronskian, wronskian6, alternatingLogDeriv, logDerivDiff, deltaLabelVector, map_sub, map_add, map_neg]; ring

end ArithmeticCore.QuadrilateralBound
