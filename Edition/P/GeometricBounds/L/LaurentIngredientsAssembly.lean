/- Reading edition
Builds the full bundle of auxiliary Laurent-series curve estimates by supplying a proof
for every field, collecting the separately proved filtration, equation, scaling, avoidance
and degeneration results.
-/

import P.GeometricBounds.T.TranscendenceAvoidanceLemma
import P.GeometricBounds.L.LocalBranchSeparation
import P.GeometricBounds.L.LaurentPoleOrderToolkit
import P.GeometricBounds.S.StandardFiltrationBasics
import P.GeometricBounds.M.MonomialLiftFromSeries
import P.GeometricBounds.D.DegenerateFiberClassification
import P.GeometricBounds.D.DiscriminantFromGenusGap
import P.GeometricBounds.F.FamilyCoefficientDescent
import P.GeometricBounds.P.PlaneEquationFacts
import P.GeometricBounds.F.FrameExistenceForFamilies
import P.GeometricBounds.R.RegularFunctionsOnNormalCurve
import P.GeometricBounds.G.GenusGapFromStandardFiltration
import P.GeometricBounds.I.IntegralParametersGrowthFunction
import P.GeometricBounds.S.ScaledPeriodsFromChartInputs
import P.GeometricBounds.T.TraceLeadingCoefficients
import P.GeometricBounds.D.DegenerationEquationCompatibility
import P.GeometricBounds.M.MatchedNormalityCriteria
import P.GeometricBounds.P.PolynomialConductorPowers
import P.GeometricBounds.P.PresentationUniquenessAndFamilies
import P.GeometricBounds.G.GramInterpolationFormula
import P.GeometricBounds.U.UniformPlanePresentation
import P.GeometricBounds.S.ScalingInvarianceOfPresentations
import P.GeometricBounds.G.GenericParameterSeparatesConductor
import P.GeometricBounds.M.MildFiberParameter
import P.GeometricBounds.T.TowerFromMarkedModelGrowthProof

namespace ArithmeticCore.MilnorWood2.LaurentBasics

theorem plane_model_presentation_steps : PlaneModelPresentationSteps where
  coordinateData3 := standard_filtration_span_holds
  equationData := plane_equation_facts_holds
  selection5 := scaling_compatibility_holds
  avoid := transcendence_avoidance_holds
  degenerate := degenerate_fiber_shape_holds
  coordinateSetup := conductor_power_containment_holds
  coordinates3 := genus_gap_properties_holds
  equations2 := discriminant_facts_holds
  lattice := normPolynomialImplication_holds
  leading := weighted_leading_term_holds
  leadingTerms := uniform_presentation_holds
  leadingCoefficients := gram_interpolation_holds
  family := weighted_family_descends
  familySpan := family_presentation_step_holds
  latticeData2 := regular_functions_on_curve_holds
  coordinateEquations := local_branch_separation_holds
  coordinateRelations := normality_criteria_holds
  nondegeneracy := mild_parameter_exists_holds
  frameData6 := stepBoundImplication_holds
  frames := exceptional_split_frames_holds
  exists_dualising_not_nodal := monomial_lift_from_series
  spanCompatibility := assembled_statement_holds
  equationCompatibility := integral_shift_step_holds
  tower_existence := tower_step_holds

end ArithmeticCore.MilnorWood2.LaurentBasics
