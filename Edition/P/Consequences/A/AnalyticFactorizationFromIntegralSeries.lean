/- Reading edition
Factors an analytic function as qᵉ times an analytic function whose value at zero has norm
at least one, using the first nonzero integral coefficient.
-/

module
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds

@[expose] public section

namespace ArithmeticResults

open Real UpperHalfPlane

private lemma has_fpower_series_of_eventual_has_sum (c : ℕ → ℂ) (φ : ℂ → ℂ)
    (h : ∀ᶠ q in nhds (0 : ℂ), HasSum (fun j : ℕ => c j * q ^ j) (φ q)) :
    HasFPowerSeriesAt φ (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 h
  set p := FormalMultilinearSeries.ofScalars ℂ c
  have hq : dist ((ρ / 2 : ℝ) : ℂ) 0 < ρ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hsum := hball hq
  have hRadius : ((ρ / 2).toNNReal : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_tendsto (l := 0) ?_
    have ht := hsum.summable.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    refine ht.congr fun n => ?_
    rw [Real.coe_toNNReal _ (by positivity), FormalMultilinearSeries.ofScalars_norm, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpos : 0 < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.2 (Real.toNNReal_pos.2 (by positivity))) hRadius
  refine (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt.congr ?_
  filter_upwards [h] with q hq
  rw [← hq.tsum_eq]
  simp [FormalMultilinearSeries.sum, p, mul_comm]

private lemma coeff_mul_eq_of_lower_coeffs_zero (B A : PowerSeries ℂ) (hB : PowerSeries.constantCoeff B = 1)
    (e : ℕ) (hA : ∀ j < e, PowerSeries.coeff j A = 0) (n : ℕ) (hn : n ≤ e) :
    PowerSeries.coeff n (B * A) = PowerSeries.coeff n A := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
  · simp [hB]
  · intro x hx hx0
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 : x.1 ≠ 0 := fun h => hx0 (Prod.ext h (by simp only at hx ⊢; omega))
    rw [hA x.2 (by omega), mul_zero]
  · intro h
    exact absurd (by simp) h
theorem analytic_factor_of_integral_series (r : ℝ) (hr : 0 < r) (φ : ℂ → ℂ) (B : PowerSeries ℂ)
    (a : PowerSeries ℤ) (e₀ : ℕ) (hφ : AnalyticOnNhd ℂ φ (Metric.closedBall 0 r))
    (hB : PowerSeries.constantCoeff B = 1) (ha : a ≠ 0) (he₀ : ∀ j < e₀, PowerSeries.coeff j a = 0)
    (hP : ∀ᶠ q in nhds (0 : ℂ), HasSum
      (fun j : ℕ => PowerSeries.coeff j (B * a.map (Int.castRingHom ℂ)) * q ^ j) (φ q)) :
    ∃ (e : ℕ) (G : ℂ → ℂ), e₀ ≤ e ∧ AnalyticOnNhd ℂ G (Metric.closedBall 0 r) ∧ 1 ≤ ‖G 0‖ ∧
      ∀ q : ℂ, φ q = q ^ e * G q := by
  classical
  set A := a.map (Int.castRingHom ℂ) with hADef
  have hex : ∃ j, PowerSeries.coeff j a ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (PowerSeries.ext fun j => by simpa using h j)
  set e := Nat.find hex
  have hlt : ∀ j < e, PowerSeries.coeff j a = 0 := fun j hj => not_not.1 (Nat.find_min hex hj)
  have hCoeffNeZero : PowerSeries.coeff e a ≠ 0 := Nat.find_spec hex
  have he : e₀ ≤ e := by
    by_contra h
    exact hCoeffNeZero (he₀ e (not_le.1 h))
  have hCoeffCast : ∀ j, PowerSeries.coeff j A = ((PowerSeries.coeff j a : ℤ) : ℂ) := fun j => by
    simp [hADef, PowerSeries.coeff_map]
  have hCoeffLow : ∀ j < e, PowerSeries.coeff j A = 0 := fun j hj => by simp [hCoeffCast, hlt j hj]
  set c : ℕ → ℂ := fun j => PowerSeries.coeff j (B * A) with hcEq
  have hp := has_fpower_series_of_eventual_has_sum c φ hP
  set G : ℕ → ℂ → ℂ := fun k => (Function.swap dslope 0)^[k] φ with hGEq2
  have hGZero : ∀ k, G k 0 = c k := by
    intro k
    show (Function.swap dslope 0)^[k] φ 0 = c k
    rw [← (hp.has_fpower_series_iterate_dslope_fslope k).coeff_zero 1,
      ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope, zero_add,
      FormalMultilinearSeries.coeff_ofScalars]
  refine ⟨e, G e, he, ?_, ?_, ?_⟩
  · set U := {z | AnalyticAt ℂ φ z}
    have hU : IsOpen U := isOpen_analyticAt ℂ φ
    have hsub : Metric.closedBall 0 r ⊆ U := fun z hz => hφ z hz
    have hUNhds : U ∈ nhds (0 : ℂ) := hU.mem_nhds (hsub (Metric.mem_closedBall_self hr.le))
    have hd : ∀ k, DifferentiableOn ℂ (G k) U := by
      intro k
      induction k with
      | zero =>
        exact fun z hz => (show AnalyticAt ℂ φ z from hz).differentiableAt.differentiableWithinAt
      | succ k ih =>
        have hk : G (k + 1) = dslope (G k) 0 := Function.iterate_succ_apply' _ _ _
        rw [hk]
        exact (Complex.differentiableOn_dslope hUNhds).2 ih
    exact ((hd e).analyticOnNhd hU).mono hsub
  · rw [hGZero, hcEq]
    simp only
    rw [coeff_mul_eq_of_lower_coeffs_zero B A hB e hCoeffLow e le_rfl, hCoeffCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hCoeffNeZero
  · intro q
    have hz : ∀ k < e, (Function.swap dslope (0 : ℂ))^[k] φ 0 = 0 := fun k hk => by
      have := hGZero k
      rw [hGEq2] at this
      simp only at this
      rw [this, hcEq]
      simp only
      rw [coeff_mul_eq_of_lower_coeffs_zero B A hB e hCoeffLow k hk.le, hCoeffLow k hk]
    have := pow_sub_smul_iterate_dslope_of_zero e hz q
    simpa [hGEq2, smul_eq_mul] using this.symm

end ArithmeticResults
