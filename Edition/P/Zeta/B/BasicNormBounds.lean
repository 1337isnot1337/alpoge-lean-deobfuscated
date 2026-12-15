/- Reading edition
Shows that self cross energy, and the squared norms of lifted families and approximants,
are at most a small power of T. Also records the elementary bounds T^(1/1000) ≥ 1 and
100eT ≤ 1.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.DigitLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem log_inner_self_le_of_vanishing_weights (hT : isAdmissible2 sc) (J : w.VanishingWeights sc Q a) :
    crossEnergy sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hOneLeY : 1 ≤ sc.Y := by linarith [sc.seven_le_Y]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.lo_le_Y⟩
  exact (crossEnergy_le_log_Y J.toBoundedStep.1 J.le_one hOneLeY hs).trans hT.2.1

theorem one_le_pow_thousandth (hT : isAdmissible2 sc) : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
  Real.one_le_rpow (by linarith [sc.hundred_le_T]) (by norm_num)

theorem hundred_e_T_le_one (hT : isAdmissible2 sc) : 100 * sc.e * sc.T ≤ 1 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have h2 : sc.T ^ (-20 : ℝ) ≤ sc.T ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have h3 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by
    rw [Real.rpow_neg hTPos.le]
    norm_cast
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := hT.2.2.trans (h2.trans h3.le)
  have hETLeInvT : sc.e * sc.T ≤ sc.T⁻¹ := by
    calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he hTPos.le
      _ = sc.T⁻¹ := by field_simp
  have hinv : 100 * sc.T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hTPos]
    exact sc.hundred_le_T
  nlinarith [hETLeInvT, hinv]

theorem norm_sq_lift_le (hT : isAdmissible2 sc) (J : w.VanishingWeights sc Q a) {X : SampleDomain → ZMod Q} (hX : Uniform2 X) :
    norm2 (J.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w J hX)).2
  have hg := log_inner_self_le_of_vanishing_weights hT J
  have h1 := one_le_pow_thousandth hT
  have hTConsequence := hundred_e_T_le_one hT
  linarith

theorem norm_sq_approximant_le (hT : isAdmissible2 sc) (J : w.VanishingWeights sc Q a) {ζ : CellStableFamily w sc q a} (hζ : CellApproximationBounds ζ)
    {X : SampleDomain → ZMod q} (hX : Uniform2 X) : norm2 (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (hζ.norm_sq_eq_weighted_step_sum X hX)).2
  have hg := log_inner_self_le_of_vanishing_weights hT J
  have h1 := one_le_pow_thousandth hT
  have hOneLeT5 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith [sc.hundred_le_T])]
    linarith [sc.hundred_le_T]
  linarith

end ZetaTheory.PrimePowerApproximation.DigitLift
