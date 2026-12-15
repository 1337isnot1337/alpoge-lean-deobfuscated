/- Reading edition
Establishes reduction identities in residue characteristic two and derives square formulas
for approximate derivation errors and weighted differential expressions.
-/

import P.Arithmetic.Q.QuadrilateralDifferentialIdentities
import P.Arithmetic.R.ResidueFieldDirectionValuations

noncomputable section
namespace ArithmeticCore.QuadrilateralBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples GaussNorm

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {S : DirectionalValuationSystem 2 K F D} {f g : F}
theorem hMulCastLe (a : f ∈ S.projectedUnitValuation.valuationSubring) (b : g ∈ S.projectedUnitValuation.valuationSubring) : residue3 S (f + g) = residue3 S f + residue3 S g := residue_add5 a b
theorem reduce_integer_sub (a : f ∈ S.projectedUnitValuation.valuationSubring) (b : g ∈ S.projectedUnitValuation.valuationSubring) : residue3 S (f - g) = residue3 S f - residue3 S g := residue_sub a b
theorem reduce_mul5 (a : f ∈ S.projectedUnitValuation.valuationSubring) (b : g ∈ S.projectedUnitValuation.valuationSubring) : residue3 S (f * g) = residue3 S f * residue3 S g := residue_mul5 a b
theorem reduce_pow4 (a : f ∈ S.projectedUnitValuation.valuationSubring) (n : ℕ) : residue3 S (f ^ n) = residue3 S f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, residue_one3]
  | succ n ih => rw [pow_succ, pow_succ, reduce_mul5 (pow_mem a n) a, ih]
theorem reduce_integer_two : residue3 S 2 = 0 := reduce_eq_zero_of_lt_one base_two_lt_one
theorem reduce_zero4 : residue3 S 0 = 0 := reduce_eq_zero_of_lt_one (by simp)
theorem two_eq_zero2 : (2 : ResidueField4 S) = 0 := by
  rw [← one_add_one_eq_two, ← residue_one3, ← hMulCastLe (one_mem _) (one_mem _), one_add_one_eq_two, reduce_integer_two]
theorem mem_valuation_subring_of_sq_le_one {w : Valuation F Γ} (a : w (f ^ 2) ≤ 1) : f ∈ w.valuationSubring :=
  (pow_le_one_iff_of_nonneg (a := w f) zero_le' two_ne_zero).1 ((map_pow _ _ _).symm.trans_le a)
variable [CharZero F] {δ q : F → F} (ap : IsApproximateDerivation2 2 S.projectedUnitValuation δ) (fr : QuadraticCorrectionBounds S.projectedUnitValuation δ q)
omit [CharZero F] in
include fr in
theorem quadratic_map_mem_valuation_subring (a : f ∈ S.projectedUnitValuation.valuationSubring) : q f ∈ S.projectedUnitValuation.valuationSubring := (fr.bound f).trans (pow_le_one' a 2)
include ap fr
theorem exists_add_error_residue_square (a : f ∈ S.projectedUnitValuation.valuationSubring) (b : g ∈ S.projectedUnitValuation.valuationSubring) : ∃ r ∈ S.projectedUnitValuation.valuationSubring,
    δ (f + g) = δ f + δ g + 2 * r ∧ residue3 S r ^ 2 = residue3 S (q (f + g)) + residue3 S (q f) + residue3 S (q g) + residue3 S f * residue3 S g := by
  obtain ⟨r, hr, e⟩ := exists_add_error_mul_two ap (z := 1) (a.trans_eq S.projectedUnitValuation.map_one.symm) (b.trans_eq S.projectedUnitValuation.map_one.symm)
  have h := reduce_eq_zero_of_lt_one ((fr.add f g).trans_lt (mul_lt_one_of_lt_of_le base_two_lt_one (pow_le_one' (max_le a b) 2)))
  have := quadratic_map_mem_valuation_subring fr a; have := quadratic_map_mem_valuation_subring fr b; have := quadratic_map_mem_valuation_subring fr (add_mem a b)
  rw [show (δ (f + g) - δ f - δ g) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [hMulCastLe, reduce_integer_sub, reduce_mul5, reduce_pow4, reduce_integer_two, reduce_zero4, residue_one3] at h
  exact ⟨r, hr, by linear_combination e, by c2 (two_eq_zero2 (S := S)), h⟩
theorem exists_leibniz_error_with_square_reduction (a : f ∈ S.projectedUnitValuation.valuationSubring) (b : g ∈ S.projectedUnitValuation.valuationSubring) : ∃ r ∈ S.projectedUnitValuation.valuationSubring,
    δ (f * g) = f * δ g + g * δ f + 2 * r ∧
      residue3 S r ^ 2 = residue3 S (q (f * g)) + residue3 S f ^ 2 * residue3 S (q g) + residue3 S g ^ 2 * residue3 S (q f) := by
  obtain ⟨r, hr, e⟩ : ∃ r ∈ S.projectedUnitValuation.valuationSubring, δ (f * g) = f * δ g + g * δ f + 2 * r := by
    obtain ⟨r, hr, e⟩ := mul_error_mem_two_mul ap f g
    exact ⟨f * g * r, by vr, by linear_combination e⟩
  have h := reduce_eq_zero_of_lt_one ((fr.mul f g).trans_lt (mul_lt_one_of_lt_of_le base_two_lt_one (pow_le_one' (mul_le_one' a b) 2)))
  have := quadratic_map_mem_valuation_subring fr a; have := quadratic_map_mem_valuation_subring fr b; have := quadratic_map_mem_valuation_subring fr (mul_mem a b)
  rw [show (δ (f * g) - f * δ g - g * δ f) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [hMulCastLe, reduce_integer_sub, reduce_mul5, reduce_pow4, reduce_integer_two, reduce_zero4, residue_one3] at h
  exact ⟨r, hr, e, by c2 (two_eq_zero2 (S := S)), h⟩
theorem exists_square_factor_error_residue {s t n k : F} (a : g ∈ S.projectedUnitValuation.valuationSubring) (b : t ∈ S.projectedUnitValuation.valuationSubring)
    (c : k ∈ S.projectedUnitValuation.valuationSubring) (hs : s * s = t) (hk : 2 * s * δ s = n + 2 * k) : ∃ r ∈ S.projectedUnitValuation.valuationSubring,
    δ (g * t) = g * n + t * δ g + 2 * r ∧
      residue3 S r ^ 2 = residue3 S (q (g * t)) + residue3 S t ^ 2 * residue3 S (q g) + residue3 S g ^ 2 * residue3 S k ^ 2 := by
  have hSqrtMem : s ∈ S.projectedUnitValuation.valuationSubring := mem_valuation_subring_of_sq_le_one (by rw [pow_two, hs]; exact b)
  obtain ⟨r, hr, e1, e2⟩ := exists_leibniz_error_with_square_reduction ap fr a b
  obtain ⟨r', hr', hRBound, hRSpec⟩ := exists_leibniz_error_with_square_reduction ap fr hSqrtMem hSqrtMem
  rw [hs] at hRBound hRSpec
  refine ⟨r + g * (k + r'), by vr, by linear_combination e1 + g * hRBound + g * hk, ?_⟩
  simp (disch := vr) only [hMulCastLe, reduce_integer_sub, reduce_mul5, reduce_pow4, reduce_integer_two, reduce_zero4, residue_one3]
  c2 (two_eq_zero2 (S := S)), e2 + residue3 S g ^ 2 * hRSpec
variable {u θ η s k : Fin 4 → F} (h : CoordinateFamily E u θ η S.projectedUnitValuation 1) (hz : S.projectedUnitValuation (1 ^ 7 * correctedDifferentialForm E u θ) ≤ S.projectedUnitValuation 8)
  (hs : ∀ i, s i * s i = θ i - θ 3 ∧ 2 * s i * δ (s i) = η i - η 3 + 2 * k i ∧ k i ∈ S.projectedUnitValuation.valuationSubring)
  (hH : S.projectedUnitValuation (quadraticSymbol E δ q (normalizedRatio u 0) (normalizedRatio u 1)) < 1 ∧ S.projectedUnitValuation (quadraticSymbol E δ q (normalizedRatio u 1) (normalizedRatio u 2)) < 1)
omit ap fr [CharZero F] in
include h in
theorem normalized_ratio_and_log_deriv_bounds : (∀ i, S.projectedUnitValuation (normalizedRatio u i) = 1) ∧ ∀ i, i ≠ 3 → S.projectedUnitValuation (logDerivError E u θ i 3) ≤ S.projectedUnitValuation 2 ∧ S.projectedUnitValuation (logDerivDiff E u i 3) = 1 ∧
    residue3 S (logDerivDiff E u i 3) = residue3 S (θ i - θ 3) := by
  refine ⟨fin_four_elim (by simpa using h.valFirstEq) h.g1 h.g2 (by simp [normalizedRatio, h.ne]), fun i hi => ?_⟩
  have a : S.projectedUnitValuation (logDerivError E u θ i 3) ≤ S.projectedUnitValuation 2 := fin_four_elim (P := fun i => S.projectedUnitValuation (logDerivError E u θ i 3) ≤ S.projectedUnitValuation 2) (by simpa using h.valuation_pow_mul_log_deriv_error_le_two)
    h.p1 h.p2 (by simp [logDerivError, logDerivDiff]) i
  have b := valuation_eq_one_of_sub_le_two h.two (h.un i 3 hi) a
  exact ⟨a, b, (residue_eq_iff_sub_lt_one b.le (h.un i 3 hi).le).2 (a.trans_lt h.two)⟩
omit ap in
include h in
theorem exists_minor_error_residue_square {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (H : S.projectedUnitValuation (quadraticSymbol E δ q (normalizedRatio u i) (normalizedRatio u j)) < 1) :
    ∃ r ∈ S.projectedUnitValuation.valuationSubring, correctedLogDeriv E u θ η δ i * logDerivDiff E u j 3 - correctedLogDeriv E u θ η δ j * logDerivDiff E u i 3 = 2 * r ∧
      residue3 S r ^ 2 = residue3 S (q (normalizedRatio u i) * (normalizedRatio u i)⁻¹ ^ 2) * residue3 S (θ j - θ 3) ^ 2 +
        residue3 S (q (normalizedRatio u j) * (normalizedRatio u j)⁻¹ ^ 2) * residue3 S (θ i - θ 3) ^ 2 + residue3 S (θ i - θ 3) * residue3 S (θ j - θ 3) := by
  obtain ⟨u1, hEnergy9⟩ := normalized_ratio_and_log_deriv_bounds h
  have a : ∀ i, q (normalizedRatio u i) * (normalizedRatio u i)⁻¹ ^ 2 ∈ S.projectedUnitValuation.valuationSubring := fun i =>
    mul_mem (quadratic_map_mem_valuation_subring fr (u1 i).le) (pow_mem (inv_mem_valuation_subring_of_eq_one (u1 i)) 2)
  have a1 := a i
  have a2 := a j
  have valuation_second_log_deriv_diff_eq_one : logDerivDiff E u i 3 ∈ S.projectedUnitValuation.valuationSubring := (hEnergy9 i hi).2.1.le
  have hSwapFix : logDerivDiff E u j 3 ∈ S.projectedUnitValuation.valuationSubring := (hEnergy9 j hj).2.1.le
  rw [quadraticSymbol, h.toDatum2.log_deriv_normalized_ratio, h.toDatum2.log_deriv_normalized_ratio, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow] at H
  rw [← (hEnergy9 i hi).2.2, ← (hEnergy9 j hj).2.2]
  generalize q (normalizedRatio u i) * (normalizedRatio u i)⁻¹ ^ 2 = x at *
  generalize q (normalizedRatio u j) * (normalizedRatio u j)⁻¹ ^ 2 = y at *
  have hEntryMem : halfSymbol E δ (normalizedRatio u i) (normalizedRatio u j) ∈ S.projectedUnitValuation.valuationSubring := mem_valuation_subring_of_sq_le_one (by
    exact (congrArg S.projectedUnitValuation (by ring)).trans_le (S.projectedUnitValuation.map_sub_le H.le
      (show x * logDerivDiff E u j 3 ^ 2 + y * logDerivDiff E u i 3 ^ 2 + logDerivDiff E u i 3 * logDerivDiff E u j 3 ∈ S.projectedUnitValuation.valuationSubring by vr)))
  have H' := reduce_eq_zero_of_lt_one H
  simp (disch := vr) only [hMulCastLe, reduce_integer_sub, reduce_mul5, reduce_pow4, reduce_integer_two, reduce_zero4, residue_one3] at H'
  refine ⟨_, hEntryMem, ?_, by c2 (two_eq_zero2 (S := S)), H'⟩
  have := h.toDatum2.normalized_ratio_properties i; have := h.toDatum2.normalized_ratio_properties j
  simp only [halfSymbol, symbol, correctedLogDeriv, h.toDatum2.hRankEq]
  generalize mixedLogDet E u θ η δ / logDerivWronskian E u = ρ
  field_simp; ring
include h hz hs
theorem exists_even_error_with_square_reduction : ∃ r ∈ S.projectedUnitValuation.valuationSubring, normalizedRatio u 0 * alternatingWronskianCombination E u θ η δ * (logDerivWronskian E u)⁻¹ +
    logDerivDiff E u 0 3 * normalizedRatio u 0 * correctedLogDeriv E u θ η δ 0 + logDerivDiff E u 1 3 * normalizedRatio u 1 * correctedLogDeriv E u θ η δ 1 + logDerivDiff E u 2 3 * normalizedRatio u 2 * correctedLogDeriv E u θ η δ 2 = 2 * r ∧
    residue3 S r ^ 2 = residue3 S (normalizedRatio u 0) * residue3 S (θ 0 - θ 3) * (residue3 S (normalizedRatio u 1) * residue3 S (θ 1 - θ 3)) +
      (residue3 S (normalizedRatio u 0) * residue3 S (θ 0 - θ 3) + residue3 S (normalizedRatio u 1) * residue3 S (θ 1 - θ 3)) * (residue3 S (normalizedRatio u 2) * residue3 S (θ 2 - θ 3)) +
      residue3 S (θ 0 - θ 3) ^ 2 * residue3 S (q (normalizedRatio u 0)) + residue3 S (θ 1 - θ 3) ^ 2 * residue3 S (q (normalizedRatio u 1)) +
      residue3 S (θ 2 - θ 3) ^ 2 * residue3 S (q (normalizedRatio u 2)) + residue3 S (normalizedRatio u 0) ^ 2 * residue3 S (k 0) ^ 2 + residue3 S (normalizedRatio u 1) ^ 2 * residue3 S (k 1) ^ 2 +
      residue3 S (normalizedRatio u 2) ^ 2 * residue3 S (k 2) ^ 2 := by
  obtain ⟨u1, hEnergy9⟩ := normalized_ratio_and_log_deriv_bounds h
  have normalized_ratio_properties : normalizedRatio u 0 ∈ S.projectedUnitValuation.valuationSubring := (u1 0).le
  have g1 : normalizedRatio u 1 ∈ S.projectedUnitValuation.valuationSubring := (u1 1).le
  have g2 : normalizedRatio u 2 ∈ S.projectedUnitValuation.valuationSubring := (u1 2).le
  have t0 : θ 0 - θ 3 ∈ S.projectedUnitValuation.valuationSubring := (h.un 0 3 (by decide)).le
  have t1 : θ 1 - θ 3 ∈ S.projectedUnitValuation.valuationSubring := (h.un 1 3 (by decide)).le
  have t2 : θ 2 - θ 3 ∈ S.projectedUnitValuation.valuationSubring := (h.un 2 3 (by decide)).le
  obtain ⟨normalized_ratio_sum_eq_one, _, a0, hResidue0⟩ := exists_square_factor_error_residue ap fr normalized_ratio_properties t0 (hs 0).2.2 (hs 0).1 (hs 0).2.1
  obtain ⟨r1, _, a1, valuation_second_log_deriv_diff_eq_one⟩ := exists_square_factor_error_residue ap fr g1 t1 (hs 1).2.2 (hs 1).1 (hs 1).2.1
  obtain ⟨r2, _, a2, hSwapFix⟩ := exists_square_factor_error_residue ap fr g2 t2 (hs 2).2.2 (hs 2).1 (hs 2).2.1
  obtain ⟨errOne, _, a3, hErrSqOne⟩ := exists_add_error_residue_square ap fr (mul_mem normalized_ratio_properties t0) (mul_mem g1 t1)
  obtain ⟨errTwo, _, residueTwo, hErrSqTwo⟩ := exists_add_error_residue_square ap fr (add_mem (mul_mem normalized_ratio_properties t0) (mul_mem g1 t1)) (mul_mem g2 t2)
  have p : ∀ i, i ≠ 3 → S.projectedUnitValuation (normalizedRatio u i * logDerivError E u θ i 3) ≤ S.projectedUnitValuation 2 ∧ ∃ r ∈ S.projectedUnitValuation.valuationSubring, δ (normalizedRatio u i * logDerivError E u θ i 3) =
      normalizedRatio u i * δ (logDerivError E u θ i 3) + logDerivError E u θ i 3 * δ (normalizedRatio u i) + 4 * r := fun i hi => by
    have c : S.projectedUnitValuation (normalizedRatio u i * logDerivError E u θ i 3) ≤ S.projectedUnitValuation 2 := by rw [map_mul, u1, one_mul]; exact (hEnergy9 i hi).1
    obtain ⟨r, hr, e⟩ := mul_error_mem_two_mul ap (normalizedRatio u i) (logDerivError E u θ i 3)
    obtain ⟨r', hr', e'⟩ := exists_mul_of_valuation_le c
    exact ⟨c, r' * r, mul_mem hr' hr, by linear_combination e + 2 * r * e'⟩
  obtain ⟨p0, s0, _, c0⟩ := p 0 (by decide)
  obtain ⟨p1, s1, _, c1⟩ := p 1 (by decide)
  obtain ⟨p2, s2, _, hP2Extra⟩ := p 2 (by decide)
  have hSum01Le := S.projectedUnitValuation.map_add_le p0 p1
  have hSum012Le := S.projectedUnitValuation.map_add_le hSum01Le p2
  have hGaussDerivLe : S.projectedUnitValuation (alternatingLogDeriv E u) ≤ S.projectedUnitValuation 2 := by simpa using h.hGaussDerivLe
  obtain ⟨weight01, _, hWeight01⟩ := exists_add_error_mul_two ap p0 p1
  obtain ⟨weight012, _, hWeight012⟩ := exists_add_error_mul_two ap hSum01Le p2
  obtain ⟨negErr, _, hNegErr⟩ := neg_error_mem_two_mul ap hSum012Le
  obtain ⟨weightP1, _, hWeightP1⟩ := exists_add_error_mul_two ap hGaussDerivLe h.p1
  obtain ⟨subErr, _, hSubErr⟩ := sub_error_mem_two_mul ap (S.projectedUnitValuation.map_add_le hGaussDerivLe h.p1) h.p2
  rw [← h.toDatum2.error_zero_three_decomposition] at hSubErr
  have hNegSumEq : -(normalizedRatio u 0 * logDerivError E u θ 0 3 + normalizedRatio u 1 * logDerivError E u θ 1 3 + normalizedRatio u 2 * logDerivError E u θ 2 3) =
      normalizedRatio u 0 * (θ 0 - θ 3) + normalizedRatio u 1 * (θ 1 - θ 3) + normalizedRatio u 2 * (θ 2 - θ 3) := by
    simp only [logDerivError]; linear_combination -h.toDatum2.weighted_log_deriv_sum_eq_zero
  rw [← Valuation.map_neg, hNegSumEq] at hSum012Le
  rw [hNegSumEq] at hNegErr
  rw [reduce_eq_zero_of_lt_one ((fr.bound _).trans_lt (pow_lt_one₀ zero_le' (hSum012Le.trans_lt h.two) two_ne_zero))] at hErrSqTwo
  have M0 : logDerivWronskian E u ≠ 0 := fun z => by simpa [z] using h.valuation_log_deriv_wronskian_eq_one hz
  refine ⟨2 * (negErr - weight012 - weight01 - s0 - s1 - s2 - normalizedRatio u 0 * (weightP1 + subErr)) - (normalized_ratio_sum_eq_one + r1 + r2 + errOne + errTwo), by vr, ?_, ?_⟩
  · have e : normalizedRatio u 0 * (δ (alternatingLogDeriv E u) + correctedDeltaDiff E u θ η δ 1 3 - correctedDeltaDiff E u θ η δ 2 3) + normalizedRatio u 1 * correctedDeltaDiff E u θ η δ 1 3 +
        normalizedRatio u 2 * correctedDeltaDiff E u θ η δ 2 3 + logDerivDiff E u 0 3 * δ (normalizedRatio u 0) + logDerivDiff E u 1 3 * δ (normalizedRatio u 1) + logDerivDiff E u 2 3 * δ (normalizedRatio u 2) =
        2 * (2 * (negErr - weight012 - weight01 - s0 - s1 - s2 - normalizedRatio u 0 * (weightP1 + subErr)) - (normalized_ratio_sum_eq_one + r1 + r2 + errOne + errTwo)) := by
      have o : ∀ i, logDerivDiff E u i 3 = logDerivError E u θ i 3 + (θ i - θ 3) := fun i => by rw [logDerivError]; ring
      simp only [correctedDeltaDiff, o]
      linear_combination hNegErr - hWeight012 - hWeight01 - c0 - c1 - hP2Extra - normalizedRatio u 0 * (hWeightP1 + hSubErr + h.deltaLabelVector) - (a0 + a1 + a2 + a3 + residueTwo)
    have hMulEq : ∀ i, normalizedRatio u i * correctedLogDeriv E u θ η δ i = δ (normalizedRatio u i) - mixedLogDet E u θ η δ * (logDerivWronskian E u)⁻¹ * logDerivDiff E u i 3 * normalizedRatio u i := fun i => by
      have := h.toDatum2.normalized_ratio_properties i
      rw [correctedLogDeriv]; field_simp
    have eL : logDerivWronskian E u * (normalizedRatio u 0 * (δ (alternatingLogDeriv E u) + correctedDeltaDiff E u θ η δ 1 3 - correctedDeltaDiff E u θ η δ 2 3) + normalizedRatio u 1 * correctedDeltaDiff E u θ η δ 1 3 +
        normalizedRatio u 2 * correctedDeltaDiff E u θ η δ 2 3) = normalizedRatio u 0 * alternatingWronskianCombination E u θ η δ - mixedLogDet E u θ η δ *
        (normalizedRatio u 0 * logDerivDiff E u 0 3 ^ 2 + normalizedRatio u 1 * logDerivDiff E u 1 3 ^ 2 + normalizedRatio u 2 * logDerivDiff E u 2 3 ^ 2) := by
      rw [alternatingWronskianCombination]
      generalize δ (alternatingLogDeriv E u) = dg
      simp only [mixedLogDet, logDerivWronskian, wronskian6, alternatingLogDeriv, map_add, map_sub]
      linear_combination (logDerivDiff E u 1 3 * correctedDeltaDiff E u θ η δ 2 3 - logDerivDiff E u 2 3 * correctedDeltaDiff E u θ η δ 1 3) * h.toDatum2.weighted_second_deriv_sum_eq_zero +
        (correctedDeltaDiff E u θ η δ 1 3 * E (logDerivDiff E u 2 3) - correctedDeltaDiff E u θ η δ 2 3 * E (logDerivDiff E u 1 3)) * h.toDatum2.weighted_log_deriv_sum_eq_zero
    linear_combination e + logDerivDiff E u 0 3 * hMulEq 0 + logDerivDiff E u 1 3 * hMulEq 1 + logDerivDiff E u 2 3 * hMulEq 2 - (logDerivWronskian E u)⁻¹ * eL +
      (normalizedRatio u 0 * (δ (alternatingLogDeriv E u) + correctedDeltaDiff E u θ η δ 1 3 - correctedDeltaDiff E u θ η δ 2 3) + normalizedRatio u 1 * correctedDeltaDiff E u θ η δ 1 3 +
        normalizedRatio u 2 * correctedDeltaDiff E u θ η δ 2 3) * mul_inv_cancel₀ M0
  · generalize θ 0 - θ 3 = x0, θ 1 - θ 3 = x1, θ 2 - θ 3 = scaled_C_zero_add_beta_le_C_zero_aux at *
    simp (disch := vr) only [hMulCastLe, reduce_integer_sub, reduce_mul5, reduce_pow4, reduce_integer_two, reduce_zero4, residue_one3] at hErrSqOne hErrSqTwo ⊢
    c2 (two_eq_zero2 (S := S)), hResidue0 + valuation_second_log_deriv_diff_eq_one + hSwapFix + hErrSqOne + hErrSqTwo
omit ap fr hz hs [CharZero F] in
theorem exists_affine_reduction_parameter : ∃ z, residue3 S (θ 0 - θ 3) = residue3 S (θ 1 - θ 3) + residue3 S (θ 2 - θ 3) ∧
    ∀ i, i ≠ 3 → residue3 S (θ i - θ 3) ≠ 0 ∧ residue3 S (normalizedRatio u i) = 1 + residue3 S (θ i - θ 3) * z := by
  obtain ⟨u1, hEnergy9⟩ := normalized_ratio_and_log_deriv_bounds h
  have two := two_eq_zero2 (S := S)
  have n : ∀ i, i ≠ 3 → residue3 S (θ i - θ 3) ≠ 0 := fun i hi z => ((residue_eq_zero_iff6 (h.un i 3 hi).le).1 z).ne (h.un i 3 hi)
  have normalized_ratio_properties : normalizedRatio u 0 ∈ S.projectedUnitValuation.valuationSubring := (u1 0).le
  have g1 : normalizedRatio u 1 ∈ S.projectedUnitValuation.valuationSubring := (u1 1).le
  have g2 : normalizedRatio u 2 ∈ S.projectedUnitValuation.valuationSubring := (u1 2).le
  have hIdxMem4 : logDerivDiff E u 0 3 ∈ S.projectedUnitValuation.valuationSubring := (hEnergy9 0 (by decide)).2.1.le
  have hOptOneMem : logDerivDiff E u 1 3 ∈ S.projectedUnitValuation.valuationSubring := h.valuation_first_log_deriv_diff_eq_one.le
  have hOptTwoMem : logDerivDiff E u 2 3 ∈ S.projectedUnitValuation.valuationSubring := h.valuation_second_log_deriv_diff_eq_one.le
  have a0 := congrArg (residue3 S) h.toDatum2.normalized_ratio_sum_eq_one
  have a1 := congrArg (residue3 S) h.toDatum2.weighted_log_deriv_sum_eq_zero
  have a2 := residue_sub (h.un 1 3 (by decide)).le (h.un 2 3 (by decide)).le
  rw [show θ 1 - θ 3 - (θ 2 - θ 3) = θ 0 - θ 3 by linear_combination -h.labelVector] at a2
  simp (disch := vr) only [hMulCastLe, reduce_integer_sub, reduce_mul5, reduce_pow4, reduce_integer_two, reduce_zero4, residue_one3] at a0 a1
  rw [(hEnergy9 0 (by decide)).2.2, (hEnergy9 1 (by decide)).2.2, (hEnergy9 2 (by decide)).2.2] at a1
  obtain ⟨z, hz⟩ : ∃ z, residue3 S (normalizedRatio u 1) = 1 + residue3 S (θ 1 - θ 3) * z :=
    ⟨(residue3 S (normalizedRatio u 1) - 1) / residue3 S (θ 1 - θ 3), by rw [mul_div_cancel₀ _ (n 1 (by decide))]; ring⟩
  have e2 : residue3 S (normalizedRatio u 2) = 1 + residue3 S (θ 2 - θ 3) * z := mul_left_cancel₀ (n 1 (by decide)) (by
    c2 two, a1 + residue3 S (normalizedRatio u 0) * a2 + (residue3 S (θ 1 - θ 3) + residue3 S (θ 2 - θ 3)) * a0 + residue3 S (θ 2 - θ 3) * hz)
  exact ⟨z, by c2 two, a2, fun i hi => ⟨n i hi, fin_four_elim (P := fun i => i ≠ 3 → residue3 S (normalizedRatio u i) = 1 + residue3 S (θ i - θ 3) * z)
    (fun _ => by c2 two, a0 + hz + e2 + z * a2) (fun _ => hz) (fun _ => e2) (fun c => (c rfl).elim) i hi⟩⟩
include hH
theorem square_reduction_of_affine_relations {y : F} {z : ResidueField4 S} (e0 : residue3 S (θ 0 - θ 3) = residue3 S (θ 1 - θ 3) + residue3 S (θ 2 - θ 3))
    (hRatioSpec2 : ∀ i, i ≠ 3 → residue3 S (θ i - θ 3) ≠ 0 ∧ residue3 S (normalizedRatio u i) = 1 + residue3 S (θ i - θ 3) * z)
    (h2 : 2 * y ∈ S.projectedUnitValuation.valuationSubring) (hL : alternatingWronskianCombination E u θ η δ * y ∈ S.projectedUnitValuation.valuationSubring)
    (hA : correctedLogDeriv E u θ η δ 1 * y ∈ S.projectedUnitValuation.valuationSubring) :
    (residue3 S (θ 1 - θ 3) * residue3 S (normalizedRatio u 0) * residue3 S (alternatingWronskianCombination E u θ η δ * y) * residue3 S (logDerivWronskian E u)⁻¹) ^ 2 =
      z ^ 2 * ((residue3 S (θ 0 - θ 3) * residue3 S (θ 1 - θ 3) * residue3 S (θ 2 - θ 3)) ^ 2 *
        (residue3 S (correctedLogDeriv E u θ η δ 1 * y) ^ 2 + residue3 S (2 * y) ^ 2 * residue3 S (q (normalizedRatio u 1) * (normalizedRatio u 1)⁻¹ ^ 2))) +
      (residue3 S (2 * y) * residue3 S (θ 1 - θ 3)) ^ 2 * (residue3 S (θ 0 - θ 3) * residue3 S (θ 1 - θ 3) * residue3 S (θ 2 - θ 3) *
        (z + residue3 S (θ 1 - θ 3) * z ^ 2) + (residue3 S (k 0) * residue3 S (normalizedRatio u 0) + residue3 S (k 1) * residue3 S (normalizedRatio u 1) +
          residue3 S (k 2) * residue3 S (normalizedRatio u 2)) ^ 2) := by
  obtain ⟨u1, hEnergy9⟩ := normalized_ratio_and_log_deriv_bounds h
  obtain ⟨r, _, a, b⟩ := exists_even_error_with_square_reduction ap fr h hz hs
  obtain ⟨r1, _, a1, valuation_second_log_deriv_diff_eq_one⟩ := exists_minor_error_residue_square (η := η) fr h (by decide) (by decide) hH.1
  obtain ⟨r2, _, a2, hSwapFix⟩ := exists_minor_error_residue_square (η := η) fr h (by decide) (by decide) hH.2
  have eq : ∀ i, residue3 S (q (normalizedRatio u i)) = residue3 S (normalizedRatio u i) ^ 2 * residue3 S (q (normalizedRatio u i) * (normalizedRatio u i)⁻¹ ^ 2) := fun i => by
    have := h.toDatum2.normalized_ratio_properties i
    rw [← reduce_pow4 (u1 i).le, ← reduce_mul5 (pow_mem (u1 i).le 2) (mul_mem (quadratic_map_mem_valuation_subring fr (u1 i).le) (pow_mem (inv_mem_valuation_subring_of_eq_one (u1 i)) 2))]
    congr 1; field_simp
  have normalized_ratio_properties : normalizedRatio u 0 ∈ S.projectedUnitValuation.valuationSubring := (u1 0).le
  have g1 : normalizedRatio u 1 ∈ S.projectedUnitValuation.valuationSubring := (u1 1).le
  have g2 : normalizedRatio u 2 ∈ S.projectedUnitValuation.valuationSubring := (u1 2).le
  have hIdxMem4 : logDerivDiff E u 0 3 ∈ S.projectedUnitValuation.valuationSubring := (hEnergy9 0 (by decide)).2.1.le
  have hOptOneMem : logDerivDiff E u 1 3 ∈ S.projectedUnitValuation.valuationSubring := h.valuation_first_log_deriv_diff_eq_one.le
  have hOptTwoMem : logDerivDiff E u 2 3 ∈ S.projectedUnitValuation.valuationSubring := h.valuation_second_log_deriv_diff_eq_one.le
  have hZAux := inv_mem_valuation_subring_of_eq_one (h.valuation_log_deriv_wronskian_eq_one hz)
  have c := congrArg (residue3 S) (show logDerivDiff E u 1 3 * normalizedRatio u 0 * (alternatingWronskianCombination E u θ η δ * y) * (logDerivWronskian E u)⁻¹ =
    2 * y * (logDerivDiff E u 1 3 * r - logDerivDiff E u 0 3 * normalizedRatio u 0 * r1 + logDerivDiff E u 2 3 * normalizedRatio u 2 * r2) - correctedLogDeriv E u θ η δ 1 * y *
      (logDerivDiff E u 0 3 ^ 2 * normalizedRatio u 0 + logDerivDiff E u 1 3 ^ 2 * normalizedRatio u 1 + logDerivDiff E u 2 3 ^ 2 * normalizedRatio u 2) by
    linear_combination y * (logDerivDiff E u 1 3 * a - logDerivDiff E u 0 3 * normalizedRatio u 0 * a1 + logDerivDiff E u 2 3 * normalizedRatio u 2 * a2))
  generalize 2 * y = x1, alternatingWronskianCombination E u θ η δ * y = scaled_C_zero_add_beta_le_C_zero_aux, correctedLogDeriv E u θ η δ 1 * y = cubic_constant_bound_le_n at *
  simp (disch := vr) only [hMulCastLe, reduce_integer_sub, reduce_mul5, reduce_pow4, reduce_integer_two, reduce_zero4, residue_one3] at c
  rw [(hEnergy9 0 (by decide)).2.2, (hEnergy9 1 (by decide)).2.2, (hEnergy9 2 (by decide)).2.2] at c
  rw [eq, eq, eq] at b
  rw [c]
  rw [(hRatioSpec2 0 (by decide)).2, (hRatioSpec2 1 (by decide)).2, (hRatioSpec2 2 (by decide)).2, e0] at *
  generalize residue3 S (θ 1 - θ 3) = t1, residue3 S (θ 2 - θ 3) = t2 at *
  c2 (two_eq_zero2 (S := S)), residue3 S x1 ^ 2 * (t1 ^ 2 * b + ((t1 + t2) * (1 + (t1 + t2) * z)) ^ 2 * valuation_second_log_deriv_diff_eq_one + (t2 * (1 + t2 * z)) ^ 2 * hSwapFix)

end ArithmeticCore.QuadrilateralBound
