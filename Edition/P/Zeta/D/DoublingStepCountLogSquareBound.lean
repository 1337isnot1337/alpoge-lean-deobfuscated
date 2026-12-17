/- Reading edition
Proves that one universal constant works for every `R ≥ 1`, `Θ ≥ 0`, and scale
parameter at least `100`: some doubling count `ν` has `(3 * R * (1 + Θ)) ^ 2 ≤ 2 ^ ν`,
and the accumulated term `8 + ν * scale * (3 * R) * log (2 ^ (ν + 1) * (3 * R) * (1 + Θ))`
is at most a constant times `scale * R * log (2 * R * (1 + Θ)) ^ 2`.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace ZetaTheory.ImportedHeightTransferSite.EqualizerDoubling

theorem exists_doubling_steps_log_sq_bound : ∃ C : ℝ, 0 < C ∧ ∀ R Θ scaleParameter : ℝ, 1 ≤ R → 0 ≤ Θ → 100 ≤ scaleParameter →
    ∃ ν : ℕ, (3 * R * (1 + Θ)) ^ 2 ≤ 2 ^ ν ∧
      8 + ν * scaleParameter * (3 * R) * Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤
        C * scaleParameter * R * Real.log (2 * R * (1 + Θ)) ^ 2 := by
  refine ⟨200, by norm_num, ?_⟩
  intro R Θ scaleParameter hR hΘ hc
  have hRNonneg : (0 : ℝ) ≤ R := by linarith
  have hRThetaNonneg : 0 ≤ R * Θ := mul_nonneg hRNonneg hΘ
  set Y := 3 * R * (1 + Θ) with hY
  set X := 2 * R * (1 + Θ) with hX
  have hThreeLeY : 3 ≤ Y := by rw [hY]; nlinarith
  have hX2 : 2 ≤ X := by rw [hX]; nlinarith
  have hYPos : 0 < Y := by linarith
  have hXPos : 0 < X := by linarith
  have hYX : Y ≤ 2 * X := by rw [hY, hX]; nlinarith
  have hex : ∃ n : ℕ, Y ^ 2 ≤ 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Y ^ 2) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  classical
  obtain ⟨ν, hν, hNuMinimal⟩ : ∃ ν : ℕ, Y ^ 2 ≤ 2 ^ ν ∧ ∀ m < ν, ¬ Y ^ 2 ≤ 2 ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hNuNeZero : ν ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hν
    nlinarith
  have hTwoPowNuLeTwiceYSq : (2 : ℝ) ^ ν ≤ 2 * Y ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
    have hk := hNuMinimal k (by omega)
    push_neg at hk
    rw [pow_succ]
    linarith
  refine ⟨ν, hν, ?_⟩
  have ha : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hLogTwoLeLogX : Real.log 2 ≤ Real.log X := (Real.log_le_log_iff (by norm_num) hXPos).2 hX2
  have hLogXNonneg : 0 ≤ Real.log X := by linarith
  have hLogYLeLogTwoAddLogX : Real.log Y ≤ Real.log 2 + Real.log X := by
    rw [← Real.log_mul (by norm_num) hXPos.ne']
    exact (Real.log_le_log_iff hYPos (by linarith)).2 hYX
  have hNuMulLogTwoBound : (ν : ℝ) * Real.log 2 ≤ 3 * Real.log 2 + 2 * Real.log X := by
    have h1 := (Real.log_le_log_iff (by positivity) (by positivity)).2 hTwoPowNuLeTwiceYSq
    rw [Real.log_mul (by norm_num) (pow_pos hYPos 2).ne', Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hK : Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤ 8 * Real.log X := by
    have he : (2 : ℝ) ^ (ν + 1) * (3 * R) * (1 + Θ) = 2 * 2 ^ ν * Y := by rw [hY]; ring
    rw [he, Real.log_mul (by positivity) hYPos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith
  have hNuMulLogXBound : (ν : ℝ) * Real.log X ≤ 7.25 * Real.log X ^ 2 := by
    have h1 : (ν : ℝ) * Real.log 2 * Real.log X ≤ (3 * Real.log 2 + 2 * Real.log X) * Real.log X :=
      mul_le_mul_of_nonneg_right hNuMulLogTwoBound hLogXNonneg
    have h2 : (ν : ℝ) * Real.log X * 0.6931471803 ≤ (ν : ℝ) * Real.log X * Real.log 2 :=
      mul_le_mul_of_nonneg_left ha.le (by positivity)
    have h3 : Real.log 2 * Real.log X ≤ Real.log X * Real.log X := mul_le_mul_of_nonneg_right hLogTwoLeLogX hLogXNonneg
    nlinarith
  have hP : (100 : ℝ) ≤ scaleParameter * R := by nlinarith
  have hLogXSqLower : (0.48 : ℝ) ≤ Real.log X ^ 2 := by nlinarith
  have hPl : (100 : ℝ) * 0.48 ≤ scaleParameter * R * Real.log X ^ 2 :=
    mul_le_mul hP hLogXSqLower (by norm_num) (by linarith)
  have hA : (ν : ℝ) * scaleParameter * (3 * R) * Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤
      (ν : ℝ) * scaleParameter * (3 * R) * (8 * Real.log X) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have hB : scaleParameter * R * ((ν : ℝ) * Real.log X) ≤ scaleParameter * R * (7.25 * Real.log X ^ 2) :=
    mul_le_mul_of_nonneg_left hNuMulLogXBound (by linarith)
  nlinarith

end ZetaTheory.ImportedHeightTransferSite.EqualizerDoubling
