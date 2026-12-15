/- Reading edition
Combines two rational torsion results at a common threshold and evaluates the exponent
parameters to obtain the explicit bound 2^(2^161).
-/

import P.AdditionalResults.R.RationalTorsionUniformityStatements
import P.Arithmetic.R.RationalSerreUniformityThreshold

open ArithmeticCore.EllipticCurves.UniformityBounds

theorem ArithmeticCore.EllipticCurves.UniformityBounds.rational_torsion_bounds {k l : ℕ} (hk : 12 * 5 + 90 = k) (hl : k + 11 = l) :
    serreUniformityOverRat (2 ^ 2 ^ l) ∧ torsionComparisonOverRat (2 ^ 2 ^ l) :=
  rational_uniformity_and_curve_relation hk hl

theorem serre_uniformity_over_rat : serreUniformityOverRat (2 ^ 2 ^ 161) :=
  (rational_torsion_bounds (k := 150) (l := 161) (by norm_num) (by norm_num)).1

theorem torsion_comparison_over_rat : torsionComparisonOverRat (2 ^ 2 ^ 161) :=
  (rational_torsion_bounds (k := 150) (l := 161) (by norm_num) (by norm_num)).2
