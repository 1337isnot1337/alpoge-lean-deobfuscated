/- Reading edition
Shows for every period pair that 6℘(ω2/2)²−g2/2 is nonzero and, when the period ratio has
imaginary part at least one, is exponentially small relative to |ω1|⁻⁴.
-/

module
public import P.Consequences.E.ExceptionalPrimeBoundReductionSteps
public import P.Consequences.W.WeierstrassNonconstancyFacts
public import P.Consequences.H.HalfPeriodFourthPowerSums

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory

theorem half_period_derivative_bound : HalfPeriodSecondDerivativeBounds := by
  intro Λ
  have ha : Λ.ω₂ / 2 ∉ Λ.lattice := Λ.ω₂_div_two_notMem_lattice
  have hArith2 : 2 * (Λ.ω₂ / 2) ∈ Λ.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Λ.ω₂_mem_lattice
  have hVal2 : 6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2 = 6 * Λ.sumInvPow (Λ.ω₂ / 2) 4 := by
    rw [← Lattice4.deriv_deriv_weierstrass_p Λ _ ha,
      HalfPeriodFourthPowerSums.deriv_derivWeierstrassP_eq3 Λ _ ha]
  refine ⟨Lattice4.second_deriv_ne_zero_at_half_period Λ ha hArith2, fun ht => ?_⟩
  have hb := HalfPeriodFourthPowerSums.norm_sumInvPow_halfPeriod_le Λ ht
  set t := |(Λ.ω₂ / Λ.ω₁).im| with htDef2
  rw [hVal2, norm_mul, neg_mul]
  set A := (‖Λ.ω₁‖ ^ 4)⁻¹ with hA
  set X := Real.exp (-(Real.pi * t)) with hX
  set E := Real.exp (-(2 * Real.pi * t)) with hE
  have hANonneg : 0 ≤ A := by positivity
  have hXNonneg : 0 ≤ X := (Real.exp_pos _).le
  have hESmall : E ≤ 1 / 20 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) HalfPeriodFourthPowerSums.exp_neg_pi_le_one_twentieth
    nlinarith [Real.pi_pos]
  have hY : (1 - E)⁻¹ ≤ 20 / 19 := by
    have hpos : 0 < 1 - E := by linarith
    have h1 : (1 - E)⁻¹ * (1 - E) = 1 := inv_mul_cancel₀ hpos.ne'
    have h0 : 0 ≤ (1 - E)⁻¹ := inv_nonneg.mpr hpos.le
    nlinarith
  have hInvNonneg : 0 ≤ (1 - E)⁻¹ := inv_nonneg.mpr (by linarith)
  have hP : Real.pi ^ 4 ≤ 99 := by
    have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 4
    norm_num at this
    linarith
  have hP0 : 0 ≤ Real.pi ^ 4 := by positivity
  have key : 160 / 3 * Real.pi ^ 4 * (1 - E)⁻¹ ≤ 10 ^ 4 := by
    have := mul_le_mul hP hY hInvNonneg (by norm_num)
    nlinarith
  have hnorm : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [hnorm]
  calc 6 * ‖Λ.sumInvPow (Λ.ω₂ / 2) 4‖ ≤ 6 * (A * (40 / 9 * Real.pi ^ 4) * (2 * (X * (1 - E)⁻¹))) := by
        linarith
    _ = A * X * (160 / 3 * Real.pi ^ 4 * (1 - E)⁻¹) := by ring
    _ ≤ A * X * 10 ^ 4 := mul_le_mul_of_nonneg_left key (mul_nonneg hANonneg hXNonneg)
    _ = 10 ^ 4 / ‖Λ.ω₁‖ ^ 4 * X := by rw [hA, div_eq_mul_inv]; ring

end ArithmeticResults.EllipticTorsionTheory
