/- Reading edition
For L = ceilLogPow W.gridExponent W.scale, prove L²/3 ≤ quadraticScaleSum ≤ intervalFirstMomentSum
≤ 2L²/5 and intervalFirstMomentSum ≤ (1 + 3/W.logScale²) · quadraticScaleSum.
-/

import P.ExplicitBounds.E.ExplicitScaleAndFrameErrorData

noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.GrowthScaleModels.ScaleAssembly

def CutoffSumComparison : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : ScaleFrameData d n),
  ((ceilLogPow W.gridExponent W.scale : ℕ) : ℝ) ^ 2 / 3 ≤ quadraticScaleSum W.scale W.sizeSet ∧
  quadraticScaleSum W.scale W.sizeSet ≤ CoordinateModels.intervalFirstMomentSum (etaOfScale W.scale) W.sizeSet ∧
  CoordinateModels.intervalFirstMomentSum (etaOfScale W.scale) W.sizeSet ≤ (1 + 3 / W.logScale ^ 2) * quadraticScaleSum W.scale W.sizeSet ∧
  CoordinateModels.intervalFirstMomentSum (etaOfScale W.scale) W.sizeSet ≤
    2 / 5 * ((ceilLogPow W.gridExponent W.scale : ℕ) : ℝ) ^ 2

private theorem small_eta_poly_le {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1 / 400) :
    (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  nlinarith [mul_nonneg h₀ h₀, mul_nonneg (mul_nonneg h₀ h₀) h₀]

theorem cutoff_sum_comparison : CutoffSumComparison := by
  intro A d n W
  have ht : (20 : ℝ) ≤ W.logScale := by
    have := W.hLogLarge.htLarge.2.1
    exact le_of_add_le_of_nonneg_right this (by positivity)
  have hb : W.gridExponent ≠ 0 := by have := W.hLogLarge.hbLarge; omega
  set t := W.logScale
  set L := t ^ W.gridExponent
  set η := etaOfScale W.scale
  set lam := ((ceilLogPow W.gridExponent W.scale : ℕ) : ℝ)
  have hη : η = (t ^ 2)⁻¹ := inv_pow _ _
  have hEtaPos : 0 < η := by rw [hη]; positivity
  have hη₁ : η ≤ 1 / 400 := by
    rw [hη, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have hL : 20 ≤ L := ht.trans (le_self_pow₀ (by linarith) hb)
  have hs := quadratic_scale_sum_approx (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    hEtaPos (by linarith) (by linarith)
  have hmem := mem_scales_bounds (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    hEtaPos (by linarith) (by linarith)
  have hX := CoordinateModels.FrameApproximation.second_window_moment_bounds (Λ := W.sizeSet) hEtaPos (by linarith)
    fun l hl => by linarith [(hmem l hl).1]
  change |quadraticScaleSum W.scale W.sizeSet - _| ≤ _ at hs
  change quadraticScaleSum W.scale W.sizeSet ≤ _ ∧ _ ≤ (1 + η) ^ 2 * quadraticScaleSum W.scale W.sizeSet at hX
  set K := quadraticScaleSum W.scale W.sizeSet
  set X := CoordinateModels.intervalFirstMomentSum η W.sizeSet
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have hLLeLam : L ≤ lam := log_pow_le_ceil
  have hLamLtLAddOne : lam < L + 1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ L by linarith)
  have hEtaMulLSqLe : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have hK : lam ^ 2 / 3 ≤ K := by nlinarith
  have hK₀ : 0 ≤ K := (by positivity : 0 ≤ lam ^ 2 / 3).trans hK
  have hsq : (1 + η) ^ 2 ≤ 1 + 3 / t ^ 2 := by rw [div_eq_mul_inv, ← hη]; nlinarith
  refine ⟨hK, hX.1, hX.2.trans (mul_le_mul_of_nonneg_right hsq hK₀), hX.2.trans ?_⟩
  have hKUpper2 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  calc (1 + η) ^ 2 * K ≤ (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hKUpper2 (sq_nonneg _)
    _ ≤ 2 / 5 * L ^ 2 :=
        mul_le_mul_of_nonneg_right (small_eta_poly_le hEtaPos.le hη₁) (sq_nonneg _)
    _ ≤ 2 / 5 * lam ^ 2 := by gcongr

end ArithBounds
