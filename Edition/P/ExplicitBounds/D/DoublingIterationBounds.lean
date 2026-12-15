/- Reading edition
Proves monotonicity of the near-independent fixed predicate and iterates the doubling step
to bound an almost superadditive functional by a geometrically decaying norm term plus
errors.
-/

import P.ExplicitBounds.D.DoublingStepProof
import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.Symmetrization
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

theorem near_indep_mono : NearIndepMono := by
  intro _ _ _ S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP hPExtra => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP hPExtra
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem numerical_error_bound (hR : TowerApproximation2.generalApproximationStatements) : IterateDoublingBound := by
  intro A d _ S I Φ a a' μ hΦ ha ha' hμ hStepHyp j
  have c0 : 0 ≤ S.degreeEstimateConstant := S.hScaleBound29.nonneg
  have hPointsMulSqNonneg : 0 ≤ S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2 := by positivity
  have hStepErrorNonneg : 0 ≤ S.stepApproximationError := Real.sqrt_nonneg _
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have hSqrtTwoLe : √2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m compatibility_of_successive_data ly hD hρ hRhoBound13 _ _ _
    simp only [pow_zero, one_mul] at hρ hRhoBound13
    have h1 := hΦ.le y ⟨compatibility_of_successive_data, ly.mono hρ, by linarith⟩
    have h2 : 0 ≤ a' * norm2 y.center2 := mul_nonneg ha' (normOf_nonneg _)
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D e m compatibility_of_successive_data ly hD hρ hRhoBound13 hsym he hm
    have hD0 := d.D_nonneg compatibility_of_successive_data
    have hRhoLeAbsSum : ρ ≤ S.quarterRootScale := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have hDoubleRhoBound : 2 ^ j * (2 * ρ) ≤ S.quarterRootScale := by rwa [← mul_assoc, ← pow_succ]
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    rw [pow_succ] at hRhoBound13
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.degreeErrorBudget := mul_nonneg (Nat.cast_nonneg j) hStepHyp
    have hDPlusErrorLe : D + 2 * S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2 ≤ S.cutoffAt := by nlinarith
    have low : S.IsBoundedFiniteIntegerStep y := ⟨compatibility_of_successive_data, ly.mono hRhoLeAbsSum, by linarith⟩
    obtain ⟨g, hoff, hnorm, hGApprox⟩ := doubling_step hR S I y e m low hsym he (by linarith)
    have fg : A.isFiniteBasic (g • y) := compatibility_of_successive_data.modularAction g
    have hSmulIntegerStep : LocalModels.IsIntegerStep (g • y) S.quarterRootScale := FiltrationApproximation.isIntegerStep_modularAction (ly.mono hRhoLeAbsSum) g
    have Dg : d.D (g • y) = d.D y := d.D_modularAction g compatibility_of_successive_data
    have hSmulProp : S.IsBoundedFiniteIntegerStep (g • y) := ⟨fg, hSmulIntegerStep, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low hSmulProp
    have hi := hΦ.inv g y hoff low
    have hPairIntegerStep : LocalModels.IsIntegerStep (y ⊞₂ g • y) (2 * ρ) := by
      rw [two_mul]; exact ly.box (FiltrationApproximation.isIntegerStep_modularAction ly g)
    have hApproxEstimate := FiltrationApproximation.defect_sum_le_add_quadratic d c0 S.hScaleBound29.box S.hOneLeFloor compatibility_of_successive_data fg (ly.mono
        hRhoLeAbsSum) hSmulIntegerStep
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2) (2 *
        e + S.stepApproximationError)
      (m + S.degreeErrorBudget) (compatibility_of_successive_data.box fg) hPairIntegerStep (by linarith) hDoubleRhoBound (by linarith) hGApprox (by linarith)
      (by linarith)
    have hT : a / √2 ^ (j + 1) * √2 = a / √2 ^ j := by
      rw [pow_succ]; field_simp
    have hScaledALe : a / √2 ^ j ≤ a := div_le_self ha (one_le_pow₀ hs1)
    have hScaledANonneg : 0 ≤ a / √2 ^ j := by positivity
    set t := a / √2 ^ j
    set T := a / √2 ^ (j + 1)
    set s := √2
    set Y := norm2 y.center2
    set Z := norm2 (y ⊞₂ g • y).center2
    have hY : 0 ≤ Y := normOf_nonneg _
    have hDoubleTEq : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hc : 0 ≤ 4 * e + S.stepApproximationError := by linarith
    have hScaledZLe : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.stepApproximationError)) :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    have hDoubleTYEq : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * hDoubleTEq
    have hScaledYLe : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSqrtTwoLe hY) ha'
    have hScaledErrorLe : t * (4 * e + S.stepApproximationError) ≤ a * (4 * e + S.stepApproximationError) :=
        mul_le_mul_of_nonneg_right hScaledALe hc
    have hTotalErrorNonneg : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.stepApproximationError) := by positivity
    nlinarith

end ArithBounds.Symmetrization
