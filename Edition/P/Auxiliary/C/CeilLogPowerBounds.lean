/- Reading edition
Studies the ceiling of a power of log J, proving it lies between the power and the next
power, along with standard logarithmic growth limits used for normalization.
-/

module

public import P.Auxiliary.S.ScaleAssemblyHypothesesAndCertificates
import P.Auxiliary.G.GeometricLadderOfScaleCentresPart2

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly

abbrev ceilLogPow (b : ℕ) (J : ℝ) : ℕ := ⌈Real.log J ^ b⌉₊

theorem log_pow_le_rpow_eventually (k : ℕ) {s : ℝ} (hs : 0 < s) : ∀ᶠ J : ℝ in atTop, Real.log J ^ k ≤ J ^ s := by
  have key := (isLittleO_log_rpow_rpow_atTop k hs).bound one_pos
  filter_upwards [key, eventually_ge_atTop 0] with J hIndexJ hJNonneg
  simp only [Real.rpow_natCast, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hJNonneg s)] at hIndexJ
  exact (le_abs_self _).trans hIndexJ

theorem tendsto_log_pow_div (k : ℕ) : Tendsto (fun J : ℝ => Real.log J ^ k / J) atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero

theorem tendsto_inv_log : Tendsto (fun J : ℝ => (Real.log J)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop

theorem tendsto_eta_of_scale : Tendsto etaOfScale atTop (𝓝 0) := by
  have h2 := tendsto_inv_log.pow 2
  rw [zero_pow two_ne_zero] at h2
  exact h2

variable {b : ℕ} {J : ℝ}

theorem tendsto_log_prime_pow_div_J (hb : b ≠ 0) : Tendsto (fun J : ℝ => Real.log J ^ b) atTop atTop :=
  (tendsto_pow_atTop hb).comp Real.tendsto_log_atTop

theorem log_pow_le_ceil : Real.log J ^ b ≤ ceilLogPow b J := Nat.le_ceil (Real.log J ^ b)

theorem one_le_ceil_log_pow (h : 3 ≤ Real.log J) : (1 : ℝ) ≤ ceilLogPow b J :=
  le_trans (one_le_pow₀ (by linarith)) log_pow_le_ceil

theorem ceil_log_pow_le (h : 3 ≤ Real.log J) : ceilLogPow b J ≤ Real.log J ^ (b + 1) := by
  have h1 : (1 : ℝ) ≤ Real.log J ^ b := one_le_pow₀ (by linarith)
  have h2 : (ceilLogPow b J : ℝ) < Real.log J ^ b + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : Real.log J ^ b + 1 ≤ Real.log J ^ b * Real.log J := by nlinarith
  rw [pow_succ]
  linarith

theorem tendsto_div_ceil_log_pow (hb : b ≠ 0) (m : ℕ) {f : ℝ → ℝ} {κ : ℝ}
    (h : ∀ᶠ J in atTop, |f J - κ * (Real.log J ^ b) ^ m| ≤ 3 * etaOfScale J * (Real.log J ^ b) ^ m) :
    Tendsto (fun J => f J / (ceilLogPow b J : ℝ) ^ m) atTop (𝓝 κ) := by
  have hpos : ∀ᶠ J in atTop, 0 < Real.log J ^ b := (tendsto_log_prime_pow_div_J hb).eventually_gt_atTop 0
  have hL : Tendsto (fun J => f J / (Real.log J ^ b) ^ m) atTop (𝓝 κ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h3 : Tendsto (fun J => 3 * etaOfScale J) atTop (𝓝 0) := by simpa using tendsto_eta_of_scale.const_mul 3
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h3
    filter_upwards [h, hpos] with J hIndexJ hJNonneg
    have hm : 0 < (Real.log J ^ b) ^ m := pow_pos hJNonneg m
    rw [Real.dist_eq, div_sub' hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm _ κ]
    exact hIndexJ
  have hr : Tendsto (fun J => ((ceilLogPow b J : ℝ) / Real.log J ^ b) ^ m) atTop (𝓝 1) := by
    simpa using (tendsto_nat_ceil_div_atTop.comp (tendsto_log_prime_pow_div_J hb)).pow m
  have hq := hL.div hr one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [hpos] with J hJNonneg
  simp only [Pi.div_apply]
  rw [div_pow, div_div_div_cancel_right₀ (pow_pos hJNonneg m).ne']

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly
