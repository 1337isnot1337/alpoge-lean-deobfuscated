/- Reading edition
Under analytic and symmetry hypotheses, bounds the deviation of nonnegative weighted
coefficient sums from their linear main term for x ≥ 16.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.C.CompletedFunctionAnalyticConditions
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.E.ExplicitPrimeCountingErrorFunctions
import P.SpecialSubvarieties.W.WeightedShortIntervalPrimeEstimates
import P.SpecialSubvarieties.S.SmoothedSumIncrementBounds

namespace Deduction2
namespace ExplicitEstimates

open Complex

private lemma explicit_error_factor_nonneg (l A M T : ℝ) (hl : 0 ≤ l) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hT : 10 ≤ T) : 0 ≤ auxiliaryLogBound l A M T := by
  unfold auxiliaryLogBound
  have hL : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_le_four]
  have hq : 0 ≤ Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4 := by
    nlinarith [sq_nonneg (Real.log (2 * T) - 9 / 5)]
  have hr : 0 ≤ 1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2) := by
    have : 0 < 2 * T - 1 / 2 := by linarith
    have : 0 < 2 * T + 1 / 2 := by linarith
    positivity
  have hLogQuadraticNonneg : 0 ≤ l / 2 * Real.log (2 * T) +
      A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4) + 11 / 5 * M := by
    nlinarith [mul_nonneg hl hL, mul_nonneg hA hq]
  have hLinearSumNonneg : 0 ≤ l / 2 + 3 / 2 * M + 3 / 2 * A := by linarith
  have hReciprocalSumNonneg : 0 ≤ l / 2 + M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
      A * (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10) := by
    nlinarith [mul_nonneg hM hr, mul_nonneg hA (by linarith : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10)]
  have hp := Real.pi_pos
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) hLogQuadraticNonneg) (mul_nonneg (by positivity) hLinearSumNonneg))
    (mul_nonneg (by positivity) hReciprocalSumNonneg)

private lemma norm_smoothed_diff_eq_abs (coeffs10 : ℕ → ℝ) (μ y h : ℝ) :
    ‖(∑ n ∈ Finset.Iic ⌊y + h⌋₊, ((coeffs10 n : ℝ) : ℂ) * (((y + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊y⌋₊, ((coeffs10 n : ℝ) : ℂ) * ((y : ℂ) - n)) -
      (h : ℂ) * ((μ : ℝ) : ℂ) * ((y + h / 2 - 3 / 2 : ℝ) : ℂ)‖ =
    |(∑ n ∈ Finset.Iic ⌊y + h⌋₊, coeffs10 n * (y + h - n) - ∑ n ∈ Finset.Iic ⌊y⌋₊, coeffs10 n * (y - n)) -
      h * μ * (y + h / 2 - 3 / 2)| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  push_cast
  ring

theorem weighted_partial_sum_error_bound {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.satisfiesAnalyticConditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.hasReflectedNormSymmetry (fun s => ∏ j ∈ S, F j s)) (w : ι → ℂ) (ω : ℝ)
    (hw : ∀ j ∈ S, ‖w j‖ ≤ ω)
    (hpos : ∀ n : ℕ, 0 ≤ (∑ j ∈ S, w j * c j n).re ∧ (∑ j ∈ S, w j * c j n).im = 0)
    (hM : (∑ j ∈ S, w j * (m j : ℂ)).im = 0) (x : ℝ) (hx : 16 ≤ x) :
    |∑ n ∈ Finset.Iic ⌊x⌋₊, (∑ j ∈ S, w j * c j n).re - (∑ j ∈ S, w j * (m j : ℂ)).re * x| ≤
      ω * primeCountingErrorTerm (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) x := by
  rcases S.eq_empty_or_nonempty with hS | hNonzero
  · subst hS
    simp [primeCountingErrorTerm, auxiliaryLogBound]
  obtain ⟨index, hj0⟩ := hNonzero
  have hω : 0 ≤ ω := le_trans (norm_nonneg _) (hw index hj0)
  have hx0 : 0 ≤ x := by linarith
  have hFourLeSqrt : 4 ≤ √x := by
    rw [show (4 : ℝ) = √16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0
  have hh : 0 < √x := by linarith
  have hTwoLeXSubSqrt : 2 ≤ x - √x := by
    nlinarith [mul_nonneg (sub_nonneg.2 hFourLeSqrt) (by linarith : (0 : ℝ) ≤ √x + 1)]
  have hxh : √x ≤ x := by linarith
  obtain ⟨coeffs10, hCoeffDef⟩ : ∃ coeffs10 : ℕ → ℝ, coeffs10 = fun n => (∑ j ∈ S, w j * c j n).re := ⟨_, rfl⟩
  have hCoeffNonneg : ∀ n, 0 ≤ coeffs10 n := fun n => by rw [hCoeffDef]; exact (hpos n).1
  have hc : ∀ n, ∑ j ∈ S, w j * c j n = ((coeffs10 n : ℝ) : ℂ) := fun n => by
    apply Complex.ext
    · rw [Complex.ofReal_re, hCoeffDef]
    · rw [Complex.ofReal_im]; exact (hpos n).2
  obtain ⟨μ, hMuDef⟩ : ∃ μ : ℝ, μ = (∑ j ∈ S, w j * (m j : ℂ)).re := ⟨_, rfl⟩
  have hWeightedSumEqMu : ∑ j ∈ S, w j * (m j : ℂ) = ((μ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, hMuDef]
    · rw [Complex.ofReal_im]; exact hM
  have hAbsMuLe : |μ| ≤ ω * ∑ j ∈ S, (m j : ℝ) := by
    rw [hMuDef]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul]
    have : ‖((m j : ℕ) : ℂ)‖ = (m j : ℝ) := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (hw j hj) (Nat.cast_nonneg _)
  have hl : 0 ≤ ∑ j ∈ S, Real.log (Q j) := Finset.sum_nonneg fun j hj => by
    have := hF j hj
    unfold Core.satisfiesAnalyticConditions at this
    exact Real.log_nonneg this.2.2.2.1
  have hA : 0 ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hSumMNonneg : 0 ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hOneLeTwiceSqrtAddOne : (1 : ℝ) ≤ 2 * (√x + 1) := by linarith
  have hUpperRatioLe : 2 * (x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have hLowerRatioLe : 2 * (x - √x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have key := weighted_short_interval_bound S F c m a b Q hF hsym w ω hw x (√x) (2 * (√x + 1))
    (by linarith) hh hOneLeTwiceSqrtAddOne hUpperRatioLe
  simp only [hc, hWeightedSumEqMu] at key
  rw [norm_smoothed_diff_eq_abs] at key
  have hLeftIntervalEstimate := weighted_short_interval_bound S F c m a b Q hF hsym w ω hw (x - √x) (√x) (2 * (√x + 1))
    hTwoLeXSubSqrt hh hOneLeTwiceSqrtAddOne hLowerRatioLe
  simp only [hc, hWeightedSumEqMu] at hLeftIntervalEstimate
  rw [norm_smoothed_diff_eq_abs] at hLeftIntervalEstimate
  have hxx : x - √x + √x = x := by ring
  rw [hxx] at hLeftIntervalEstimate
  have hUpperEstimate := smoothed_sum_increment_ge coeffs10 hCoeffNonneg x (√x) hx0 hh
  have hlo := smoothed_sum_decrement_le coeffs10 hCoeffNonneg x (√x) hh hxh
  have hg : ∀ n, (∑ j ∈ S, w j * c j n).re = coeffs10 n := fun n => by rw [hCoeffDef]
  simp only [hg, ← hMuDef]
  set l := ∑ j ∈ S, Real.log (Q j) with hlDef
  set A := ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) with hADef
  set M := ∑ j ∈ S, (m j : ℝ) with hMDef
  set Z := auxiliaryLogBound l A M (2 * (√x + 1)) with hZDef
  set ψ := ∑ n ∈ Finset.Iic ⌊x⌋₊, coeffs10 n with hPsiEq
  have hZNonneg : 0 ≤ Z := explicit_error_factor_nonneg l A M _ hl hA hSumMNonneg (by linarith)
  have hSqrtLeShifted : √x ≤ √(x + √x) := Real.sqrt_le_sqrt (by linarith)
  have hLogLeShifted : Real.log x ≤ Real.log (x + √x) := Real.log_le_log (by linarith) (by linarith)
  set shiftedError := √(x + √x) * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log (x + √x) + 1) +
    A * (Real.log (x + √x) + 3 / 2) with hBMax
  have hErrorLeShifted : √x * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log x + 1) +
      A * (Real.log x + 3 / 2) ≤ shiftedError := by
    nlinarith [mul_le_mul_of_nonneg_right hSqrtLeShifted hZNonneg, mul_le_mul_of_nonneg_left hLogLeShifted hSumMNonneg,
      mul_le_mul_of_nonneg_left hLogLeShifted hA]
  have hWeightedErrorLe := mul_le_mul_of_nonneg_left hErrorLeShifted hω
  have hKeyBounds := abs_le.mp key
  have hShiftedBounds := abs_le.mp hLeftIntervalEstimate
  have hU : ψ ≤ μ * (x + √x / 2 - 3 / 2) + ω * shiftedError := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [hKeyBounds.2, hUpperEstimate]
  have hL : μ * (x - √x + √x / 2 - 3 / 2) - ω * (√x * Z + 4 * (l + 3 * A + 3 * M) +
      M * (Real.log x + 1) + A * (Real.log x + 3 / 2)) ≤ ψ := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [hShiftedBounds.1, hlo]
  have hMuLeOmegaM : μ ≤ ω * M := (le_abs_self μ).trans hAbsMuLe
  have hm1 := mul_le_mul_of_nonneg_right hMuLeOmegaM (by linarith : (0 : ℝ) ≤ √x / 2 + 3 / 2)
  have hMuMulShiftLe := mul_le_mul_of_nonneg_right hMuLeOmegaM (by linarith : (0 : ℝ) ≤ √x / 2 - 3 / 2)
  have hOmegaMNonneg : 0 ≤ ω * M := mul_nonneg hω hSumMNonneg
  have hP : shiftedError + M * (√x / 2 + 3 / 2) ≤ primeCountingErrorTerm l A M x := by
    unfold primeCountingErrorTerm
    rw [← hZDef]
    linarith
  have hP' := mul_le_mul_of_nonneg_left hP hω
  rw [abs_le]
  constructor
  · linarith [hL, hm1, hWeightedErrorLe, hP']
  · linarith [hU, hMuMulShiftLe, hOmegaMNonneg, hP']

end ExplicitEstimates
end Deduction2
