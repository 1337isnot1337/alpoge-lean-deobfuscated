/- Reading edition
Shows the scale parameter is at least 10⁸ for nonnegative height and deduces that a prime
exceeding its thirtieth power is at least 3 while the parameter is at least 2.
-/

module
public import P.Consequences.I.IsogenyEstimateStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate

open Real

namespace ScaleParameterBasics

theorem scale_parameter_ge_ten_pow_eight (d p : ℕ) {h : ℝ} (hh : 0 ≤ h) : (10 : ℝ) ^ 8 ≤ torsionHeightBound d h p := by
  unfold torsionHeightBound
  have hp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have : 0 ≤ (10 : ℝ) ^ 4 * d * (h + Real.log p + 1) := by positivity
  linarith

end ScaleParameterBasics

theorem scale_parameter_basics_holds : ScaleParameterBasics := by
  intro p d h _ hh hlt
  have hAuxBound := ScaleParameterBasics.scale_parameter_ge_ten_pow_eight d p (h := h) hh
  have h2 : (2 : ℝ) ≤ torsionHeightBound d h p := le_trans (by norm_num) hAuxBound
  have hPowBound8 : torsionHeightBound d h p ≤ torsionHeightBound d h p ^ 30 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hp : (2 : ℝ) < p := by linarith
  refine ⟨?_, h2⟩
  have : 2 < p := by exact_mod_cast hp
  omega

end ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate
