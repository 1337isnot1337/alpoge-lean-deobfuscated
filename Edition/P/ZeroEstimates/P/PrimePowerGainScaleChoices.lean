/- Reading edition
Verifies bounds for two choices of the lower scale and rewrites the approximation gain
explicitly when the lower scale equals λ/k.
-/

module
public import P.ZeroEstimates.T.ThresholdApproximationOfIntervalBlocks

@[expose] public section

noncomputable section
namespace ZeroEstimates.PrimePowerApproximation

theorem lam_div_ceil_multiple_bounds {lo lam : ℝ} (hlo : 0 < lo) (hLamLowerBound : 0 < lam) {k m : ℕ} (hm : 1 ≤ m)
    (hk : k = ⌈lam / lo⌉₊ * m) : 0 < lam / k ∧ lam / k ≤ lo := by
  have hq : 0 < lam / lo := div_pos hLamLowerBound hlo
  have hc : 0 < ⌈lam / lo⌉₊ := Nat.ceil_pos.mpr hq
  have hcR : (0 : ℝ) < (⌈lam / lo⌉₊ : ℝ) := Nat.cast_pos.mpr hc
  have hOneLeM : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hKEqCeilMulM : (k : ℝ) = (⌈lam / lo⌉₊ : ℝ) * m := by rw [hk]; push_cast; ring
  have hkPos : (0 : ℝ) < k := by rw [hKEqCeilMulM]; nlinarith
  have hle : lam / lo ≤ k := by
    rw [hKEqCeilMulM]
    have := Nat.le_ceil (lam / lo)
    nlinarith
  refine ⟨div_pos hLamLowerBound hkPos, ?_⟩
  rw [div_le_iff₀ hkPos]
  rw [div_le_iff₀ hlo] at hle
  linarith

theorem twice_lo_scaled_bounds {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi) {k : ℕ} (hk : 8 * hi / lo + 1 ≤ k) :
    0 < 2 * lo * (1 - 1 / (k : ℝ)) ∧ 2 * lo * (1 - 1 / (k : ℝ)) < k * (2 * lo * (1 - 1 / (k : ℝ))) ∧
      2 * lo * (1 / (2 * lo * (1 - 1 / (k : ℝ))) - 1 / (k * (2 * lo * (1 - 1 / (k : ℝ))))) = 1 ∧
      8 * hi ≤ k * (2 * lo * (1 - 1 / (k : ℝ))) := by
  have hEightLtRatio : 8 < 8 * hi / lo := by rw [lt_div_iff₀ hlo]; nlinarith
  have hOneLtK : (1 : ℝ) < k := by linarith
  have hkPos : (0 : ℝ) < k := by linarith
  have hkNeZero : (k : ℝ) ≠ 0 := hkPos.ne'
  have hinv : 1 / (k : ℝ) < 1 := by rw [div_lt_one hkPos]; exact hOneLtK
  have ht : 0 < 2 * lo * (1 - 1 / (k : ℝ)) := by
    have : 0 < 1 - 1 / (k : ℝ) := by linarith
    positivity
  have hKFactorEq : (k : ℝ) * (2 * lo * (1 - 1 / (k : ℝ))) = 2 * lo * (k - 1) := by
    field_simp
  have hsub : 8 * hi ≤ lo * (k - 1) := by
    have : 8 * hi / lo ≤ k - 1 := by linarith
    rw [div_le_iff₀ hlo] at this
    linarith
  refine ⟨ht, lt_mul_of_one_lt_left ht hOneLtK, ?_, ?_⟩
  · have hKSubOne : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [hKFactorEq]
    have ht' : 2 * lo * (1 - 1 / (k : ℝ)) = 2 * lo * (k - 1) / k := by field_simp
    rw [ht']
    field_simp
  · rw [hKFactorEq]
    nlinarith

theorem gain_at_lam_div_nat {lam : ℝ} (hLamLowerBound : 0 < lam) {k : ℕ} (hk : 0 < k) (μ : ℝ) :
    auxiliary_structure_of_components (lam / k) lam μ = 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam := by
  have hkNeZero : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold auxiliary_structure_of_components
  have : μ / (lam / k) = μ * k / lam := by field_simp
  rw [this]
  ring

end ZeroEstimates.PrimePowerApproximation
