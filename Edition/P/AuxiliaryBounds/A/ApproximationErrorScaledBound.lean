/- Reading edition
For S ≥ 100 and parameters τ′ and h in the allowed ranges, bounds the approximation error
times 4S² by S⁻⁴.
-/

module
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ApproximationErrorBounds
open ZeroEstimates

theorem approximationError_scaled_le {S τ' h : ℝ} (hS : 100 ≤ S) (hTauPrimeNonneg : 0 ≤ τ') (hτ : τ' ≤ 5 * S * tau2 S)
    (hh₀ : 0 ≤ h) (hh : h ≤ S) : 4 * S * S * hKBound6 τ' h ≤ S⁻¹ ^ 4 := by
  have hSp : 0 < S := by linarith
  set u := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hSp
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have hSEqInvU : S = u⁻¹ := by rw [hu, inv_inv]
  have hTauPrimeLeUPowProduct : τ' ≤ u ^ 16 * (5 * u ^ 3) := by
    have : 5 * S * tau2 S = u ^ 16 * (5 * u ^ 3) := by
      rw [tau2, ← hu, hSEqInvU]; field_simp
    linarith
  have hc0 : 0 < 5 * u ^ 3 := by positivity
  have hc1 : 5 * u ^ 3 ≤ 1 / 160000 := by
    calc 5 * u ^ 3 ≤ 5 * (1 / 100) ^ 3 := by gcongr
      _ ≤ 1 / 160000 := by norm_num
  have hThreeQuarterPowLe : (5 * u ^ 3) ^ ((3 : ℝ) / 4) ≤ 1 / 400 := by
    calc (5 * u ^ 3) ^ ((3 : ℝ) / 4) ≤ (5 * u ^ 3) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hc0 (by linarith) (by norm_num)
      _ = Real.sqrt (5 * u ^ 3) := by rw [Real.sqrt_eq_rpow]
      _ ≤ 1 / 400 := by
          rw [Real.sqrt_le_left (by norm_num)]
          calc 5 * u ^ 3 ≤ 1 / 160000 := hc1
            _ = (1 / 400) ^ 2 := by norm_num
  have hr : τ' ^ ((3 : ℝ) / 4) ≤ u ^ 12 * (1 / 400) := by
    calc τ' ^ ((3 : ℝ) / 4) ≤ (u ^ 16 * (5 * u ^ 3)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hTauPrimeNonneg hTauPrimeLeUPowProduct (by norm_num)
      _ = u ^ 12 * (5 * u ^ 3) ^ ((3 : ℝ) / 4) := by
          rw [Real.mul_rpow (by positivity) hc0.le, ← Real.rpow_natCast u 16, ← Real.rpow_mul hu0.le]
          norm_num
      _ ≤ u ^ 12 * (1 / 400) := by gcongr
  have hTauPrimeMulHLe : τ' * h ≤ 5 * u ^ 18 := by
    calc τ' * h ≤ u ^ 16 * (5 * u ^ 3) * S := mul_le_mul hTauPrimeLeUPowProduct hh hh₀ (by positivity)
      _ = 5 * u ^ 18 := by rw [hSEqInvU]; field_simp
  have hUEighteenLeUTwelveDiv : u ^ 18 ≤ u ^ 12 / 1000 := by
    have : u ^ 6 ≤ 1 / 1000 := by
      calc u ^ 6 ≤ (1 / 100) ^ 6 := by gcongr
        _ ≤ 1 / 1000 := by norm_num
    have h12 : 0 < u ^ 12 := by positivity
    calc u ^ 18 = u ^ 12 * u ^ 6 := by ring
      _ ≤ u ^ 12 * (1 / 1000) := by gcongr
      _ = u ^ 12 / 1000 := by ring
  have hx : 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ (u ^ 6 / 4) ^ 2 := by nlinarith [pow_pos hu0 12]
  have hk : hKBound6 τ' h ≤ u ^ 6 / 4 := by
    rw [hKBound6, Real.sqrt_le_left (by positivity)]
    exact hx
  calc 4 * S * S * hKBound6 τ' h ≤ 4 * S * S * (u ^ 6 / 4) := by gcongr
    _ = u ^ 4 := by rw [hSEqInvU]; field_simp

end ZeroEstimates.Field.Quantitative2.ApproximationErrorBounds
