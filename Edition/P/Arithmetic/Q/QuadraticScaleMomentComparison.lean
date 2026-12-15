/- Reading edition
Compares the quadratic scale sum with the interval first moment sum and bounds both using
the square of the rounded scale cutoff.
-/

import P.Arithmetic.P.PlainLimitSystemRequirements

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.ScaleApproximation.Setup2.MomentComparison
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly

theorem inflated_moment_le_two_fifths {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have e3 : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

theorem scale_moment_bounds : scaleMomentBounds := by
  intro A d n W
  have hB := W.hGrowth3
  have hTwentyLe : (20 : ℝ) ≤ W.t := by
    have h := hB.htLarge.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < W.t := by linarith
  have b1 : 1 ≤ W.b := by have := hB.hbLarge; omega
  have hη : etaOfScale W.t = (W.t ^ 2)⁻¹ := by
    show W.t⁻¹ ^ 2 = _
    rw [inv_pow]
  have hEtaPos3 : 0 < etaOfScale W.t := by rw [hη]; positivity
  have hEtaMulSq : etaOfScale W.t * W.t ^ 2 = 1 := by rw [hη]; field_simp
  have hSqLower : (400 : ℝ) ≤ W.t ^ 2 := by nlinarith
  have hEtaLe2 : etaOfScale W.t ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left hSqLower hEtaPos3.le]
  have hEtaLtQuarter : etaOfScale W.t < 1 / 4 := by linarith
  have hPowLower : (20 : ℝ) ≤ W.t ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ W.t) b1
    rw [pow_one] at this
    linarith
  have hPowPos2 : 0 < W.t ^ W.b := by linarith
  have hs := quadratic_scale_sum_approx (θ := 1 / 2) (η := etaOfScale W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    hEtaPos3 hEtaLtQuarter hPowPos2
  have hmem := mem_scales_bounds (θ := 1 / 2) (η := etaOfScale W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    hEtaPos3 hEtaLtQuarter hPowPos2
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := CoordinateModels.FrameApproximation.second_window_moment_bounds hEtaPos3 hEtaLtQuarter hΛ
  have hk : ackermannBound2 W.t W.Λ = ∑ l ∈ exists_bounded_tagged_contractions (1 / 2) (etaOfScale W.t) (W.t ^ W.b),
      PrimeCoordinates.lo (etaOfScale W.t) l ^ 2 * PrimeCoordinates.dyadicScale (etaOfScale W.t) := rfl
  have hCancels2 : CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ = CoordinateModels.intervalFirstMomentSum (etaOfScale W.t)
      (exists_bounded_tagged_contractions (1 / 2) (etaOfScale W.t) (W.t ^ W.b)) := rfl
  rw [← hk] at hs
  replace hX : ackermannBound2 W.t W.Λ ≤ CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ ∧
      CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ ≤ (1 + etaOfScale W.t) ^ 2 * ackermannBound2 W.t W.Λ := hX
  have hLeLam : W.t ^ W.b ≤ ((ceilLogPow W.b W.t : ℕ) : ℝ) := log_pow_le_ceil
  have hLamLt : ((ceilLogPow W.b W.t : ℕ) : ℝ) < W.t ^ W.b + 1 := Nat.ceil_lt_add_one hPowPos2.le
  set L := W.t ^ W.b with hL
  set K := ackermannBound2 W.t W.Λ with hK
  set X := CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ with hLiftEq
  set η := etaOfScale W.t with hEtaDef
  set lam := ((ceilLogPow W.b W.t : ℕ) : ℝ) with hLamBound
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have hEtaSqLe : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have hKLower2 : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have hKBound2 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have hLamNonneg2 : 0 ≤ lam := by positivity
  have hLamSqLe : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have hSqLe4 : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / W.t ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right hSqLe4 K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left hKBound2 (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (inflated_moment_le_two_fifths hEtaPos3.le hEtaLe2) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul hLeLam hLeLam hPowPos2.le hLamNonneg2
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) = (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end ArithmeticCore.E.ScaleApproximation.Setup2.MomentComparison
