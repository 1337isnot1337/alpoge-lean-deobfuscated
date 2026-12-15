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
  refine ⟨B, hB.trans hm, fun P hP hBControl => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP hBControl
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem numerical_error_bound (hR : TowerApproximation2.generalApproximationStatements) : IterateDoublingBound := by
  intro A d _ S I Φ a a' μ hΦ ha ha' hμ hKParam j
  have c0 : 0 ≤ S.scaleParameter2 := S.hA8.nonneg
  have hSqTermNonneg : 0 ≤ S.scaleParameter2 * (S.absSum : ℝ) ^ 2 := by positivity
  have hStepError : 0 ≤ S.stepApproximationError := Real.sqrt_nonneg _
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have hLowerBound3 : √2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m hFixE ly hD hρ hUpperBound2 _ _ _
    simp only [pow_zero, one_mul] at hρ hUpperBound2
    have h1 := hΦ.le y ⟨hFixE, ly.mono hρ, by linarith⟩
    have h2 : 0 ≤ a' * norm2 y.center2 := mul_nonneg ha' (normOf_nonneg _)
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D e m hFixE ly hD hρ hUpperBound2 hsym he hm
    have hD0 := d.D_nonneg hFixE
    have hRhoAux : ρ ≤ S.absSum := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have hRhoEstimate : 2 ^ j * (2 * ρ) ≤ S.absSum := by rwa [← mul_assoc, ← pow_succ]
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    rw [pow_succ] at hUpperBound2
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.degreeErrorBudget := mul_nonneg (Nat.cast_nonneg j) hKParam
    have hDLe : D + 2 * S.scaleParameter2 * (S.absSum : ℝ) ^ 2 ≤ S.cutoffAt := by nlinarith
    have low : S.IsFiniteInf y := ⟨hFixE, ly.mono hRhoAux, by linarith⟩
    obtain ⟨g, hoff, hnorm, hLocalEstimate⟩ := doubling_step hR S I y e m low hsym he (by linarith)
    have fg : A.isFiniteBasic (g • y) := hFixE.modularAction g
    have size2 : LocalModels.IsIntegerStep (g • y) S.absSum := FiltrationApproximation.isIntegerStep_modularAction (ly.mono hRhoAux) g
    have Dg : d.D (g • y) = d.D y := d.D_modularAction g hFixE
    have hShortGY : S.IsFiniteInf (g • y) := ⟨fg, size2, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low hShortGY
    have hi := hΦ.inv g y hoff low
    have hBox4 : LocalModels.IsIntegerStep (y ⊞₂ g • y) (2 * ρ) := by
      rw [two_mul]; exact ly.box (FiltrationApproximation.isIntegerStep_modularAction ly g)
    have hProduct3 := FiltrationApproximation.defect_sum_le_add_quadratic d c0 S.hA8.box S.hOneLeFloor hFixE fg (ly.mono
        hRhoAux) size2
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.scaleParameter2 * (S.absSum : ℝ) ^ 2) (2 *
        e + S.stepApproximationError)
      (m + S.degreeErrorBudget) (hFixE.box fg) hBox4 (by linarith) hRhoEstimate (by linarith) hLocalEstimate (by linarith)
      (by linarith)
    have hT : a / √2 ^ (j + 1) * √2 = a / √2 ^ j := by
      rw [pow_succ]; field_simp
    have hLe2 : a / √2 ^ j ≤ a := div_le_self ha (one_le_pow₀ hs1)
    have hPos12 : 0 ≤ a / √2 ^ j := by positivity
    set t := a / √2 ^ j
    set T := a / √2 ^ (j + 1)
    set s := √2
    set Y := norm2 y.center2
    set Z := norm2 (y ⊞₂ g • y).center2
    have hY : 0 ≤ Y := normOf_nonneg _
    have hTwoDivT : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hc : 0 ≤ 4 * e + S.stepApproximationError := by linarith
    have k2 : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.stepApproximationError)) :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    have hLower8 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * hTwoDivT
    have hFirstTerm : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLowerBound3 hY) ha'
    have hMulLe18 : t * (4 * e + S.stepApproximationError) ≤ a * (4 * e + S.stepApproximationError) :=
        mul_le_mul_of_nonneg_right hLe2 hc
    have hMulBound7 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.stepApproximationError) := by positivity
    nlinarith

end ArithBounds.Symmetrization
