/- Reading edition
Proves that normalized height is unchanged under number field extensions by scaling
logarithmic height by the relative field degree.
-/

module
public import P.Consequences.U.UniformFermatEquationConsequences
public import P.Roth.H.HeightUnderExtensionsAndAutomorphisms

@[expose] public section

namespace ArithmeticResults

open StatementData NumberField Height Module

private theorem log_height_one_algebra_map (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have thetaLevel : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← thetaLevel, ArithmeticCore.Roth2.Subspace2.mul_height_algebra_map2, Real.log_pow]

theorem height_invariant_under_extension : HeightInvariantUnderExtension := by
  intro K F _ _ _ _ _ z
  have _ : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hk : (0 : ℝ) < finrank K F := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, log_height_one_algebra_map, ← Module.finrank_mul_finrank ℚ K F]
  push_cast
  rw [mul_comm (finrank ℚ K : ℝ)]
  exact mul_div_mul_left _ _ hk.ne'

end ArithmeticResults
