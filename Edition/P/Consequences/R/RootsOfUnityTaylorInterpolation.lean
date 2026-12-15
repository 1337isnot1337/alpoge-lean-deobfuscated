/- Reading edition
Establishes bounded Taylor expansions on the unit disk and computes how interpolation at
scaled roots of unity reduces monomial exponents modulo n.
-/

module
public import P.Consequences.E.ExceptionalPrimeBoundReductionSteps

public section

namespace ArithmeticResults.EllipticTorsionTheory

open Real Complex Finset

namespace RootsOfUnityInterpolation

theorem exists_bounded_power_series_on_unit_disk {φ : ℂ → ℂ} {M : ℝ} (hφ : DifferentiableOn ℂ φ (Metric.closedBall 0 1))
    (hM : ∀ s, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) :
    ∃ a : ℕ → ℂ, (∀ m, ‖a m‖ ≤ M) ∧ ∀ s : ℂ, ‖s‖ < 1 → HasSum (fun m ↦ a m * s ^ m) (φ s) := by
  have hp := hφ.hasFPowerSeriesOnBall (R := 1) one_pos
  simp only [NNReal.coe_one] at hp
  refine ⟨fun m ↦ (cauchyPowerSeries φ 0 1).coeff m, fun m ↦ ?_, fun s hs ↦ ?_⟩
  · rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
    refine (norm_cauchyPowerSeries_le φ 0 1 m).trans ?_
    have hcont : Continuous fun θ : ℝ ↦ ‖φ (circleMap 0 1 θ)‖ :=
      (hφ.continuousOn.comp_continuous (continuous_circleMap 0 1)
        (fun θ ↦ by simp [Metric.mem_closedBall])).norm
    have hint : ∫ θ : ℝ in 0..2 * π, ‖φ (circleMap 0 1 θ)‖ ≤ ∫ _ : ℝ in 0..2 * π, M :=
      intervalIntegral.integral_mono_on (by positivity) (hcont.intervalIntegrable _ _)
        intervalIntegrable_const (fun θ _ ↦ hM _ (by simp))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    have h2 : 0 < 2 * π := by positivity
    calc (2 * π)⁻¹ * (∫ θ : ℝ in 0..2 * π, ‖φ (circleMap 0 1 θ)‖) * |(1 : ℝ)|⁻¹ ^ m
        ≤ (2 * π)⁻¹ * (2 * π * M) := by
          rw [abs_one, inv_one, one_pow, mul_one]; gcongr
      _ = M := by field_simp
  · have hy : s ∈ Metric.eball (0 : ℂ) ((1 : NNReal) : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right]; exact_mod_cast hs
    simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff, mul_comm] using hp.hasSum hy

theorem sum_root_power_ratio {n : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω n) (ρ : ℂ) (m : ℕ) {k : ℕ}
    (hk : k < n) :
    ∑ i ∈ range n, (ρ * ω ^ i) ^ m / (ρ * ω ^ i) ^ k =
      if k = m % n then n * (ρ ^ m / ρ ^ k) else 0 := by
  have hn : 0 < n := by omega
  have hOmegaNeZero : ω ≠ 0 := hω.ne_zero hn.ne'
  have hPowMod : ω ^ m = ω ^ (m % n) := by
    conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  have hTermBound20 : ∀ i, (ρ * ω ^ i) ^ m / (ρ * ω ^ i) ^ k =
      ρ ^ m / ρ ^ k * (ω ^ (m % n) / ω ^ k) ^ i := by
    intro i
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm i m, mul_comm i k, pow_mul, pow_mul,
      hPowMod, mul_div_mul_comm, div_pow]
  rw [sum_congr rfl fun i _ ↦ hTermBound20 i, ← mul_sum]
  split_ifs with h
  · subst h
    simp [div_self (pow_ne_zero _ hOmegaNeZero), mul_comm]
  · have hx1 : ω ^ (m % n) / ω ^ k ≠ 1 := by
      intro h1
      rw [div_eq_one_iff_eq (pow_ne_zero _ hOmegaNeZero)] at h1
      exact h (hω.pow_inj hk (Nat.mod_lt _ hn) h1.symm)
    have hxn : (ω ^ (m % n) / ω ^ k) ^ n = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm _ n, mul_comm k n, pow_mul, pow_mul,
        hω.pow_eq_one, one_pow, one_pow, div_one]
    rw [geom_sum_eq hx1, hxn, sub_self, zero_div, mul_zero]

theorem root_interpolation_monomial {n : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω n) (hn : 0 < n) (ρ s : ℂ)
    (m : ℕ) :
    ∑ k ∈ range n, s ^ k / n * ∑ i ∈ range n, (ρ * ω ^ i) ^ m / (ρ * ω ^ i) ^ k =
      s ^ (m % n) * (ρ ^ m / ρ ^ (m % n)) := by
  rw [sum_congr rfl fun k hk ↦ by rw [sum_root_power_ratio hω ρ m (mem_range.1 hk)]]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, Nat.mod_lt _ hn, ite_true]
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end RootsOfUnityInterpolation

end ArithmeticResults.EllipticTorsionTheory
