/- Reading edition
Instantiates the analytic theta foundations and combines the proved reduction, addition
and growth results with assumed estimates and algebraic dependence to derive the theta
system statement.
-/

import P.AdditionalResults.E.ExponentialGrowthLatticeThetaSeries
import P.AdditionalResults.C.CharacteristicReductionBySums
import P.AdditionalResults.Q.QuarticThetaAdditionFormula
import P.AdditionalResults.T.ThetaCoordinateDerivatives
import P.AdditionalResults.D.DerivativeRankDistance
import P.Siegel.A.AnalyticityOfExponentialSums

set_option autoImplicit false
namespace GrowthBounds.P

theorem profileMoment : ThetaAnalyticFoundations := M.exp_growth_properties_hold Siegel2.AnalyticUniformization.exp_series_analyticity_proof
theorem final_assembly (auxInput5 : NormalizedThetaEstimates) (alg : AlgebraicDependenceFromInputs) : ThetaSystemFromGrowthBounds :=
  weight_bound_proof profileMoment auxInput5 (derivative_formula_proof profileMoment (thetaDecomposition_holds profileMoment) auxInput5 (quartic_relation_proof profileMoment (thetaDecomposition_holds profileMoment) theta_quartic_addition_holds auxInput5)) (alg profileMoment (thetaDecomposition_holds profileMoment) auxInput5)

end GrowthBounds.P
