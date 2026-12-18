/- Reading edition
Combines plane intersection, discriminant, branch and reduction estimates to derive plane
curve height bounds, explicit consequences and good reduction outside finitely many
places.
-/

import P.GeometricBounds.F.FiltrationTheoremAssembly
import P.GeometricBounds.H.HeightBaseChangeInvariance
import P.GeometricBounds.F.FinitePlaceFactsForNumberFields
import P.GeometricBounds.G.GoodReductionViaSaturatedFiltrations
import P.GeometricBounds.P.ProjectiveAreaBoundOnPlaneCurves
import P.GeometricBounds.L.LaurentBranchPropertiesAssembly
import P.GeometricBounds.C.CechObstructionSpanForPlaneBranches
import P.GeometricBounds.P.PlaneDiscriminantDeterminantCharacterization
import P.GeometricBounds.B.BranchDiscriminantCriterionFromIdealSquare
import P.GeometricBounds.G.GoodReductionFromSmoothFiltration
import P.GeometricBounds.A.ArchimedeanDiscriminantGradientBound
import P.GeometricBounds.C.ConvergentLaurentEvaluationOnPlaneBranches
import P.GeometricBounds.D.DivisibilityOfBranchVanishingProof
import P.GeometricBounds.R.ResidueSpecializationDiscriminantLift
import P.GeometricBounds.S.SmoothnessOfNormalFiltrationProof
import P.GeometricBounds.P.PlaneModelFromPoleOrderGaps
import P.GeometricBounds.P.PlaneBranchNormalityAndDenominators
import P.GeometricBounds.P.PlaneCurveHeightFromPointHeightAssembly
import P.GeometricBounds.P.PointedCurveAssemblyFromPlaneCurve
import P.GeometricBounds.P.ProjectiveChangeOfCoordsNormalization
import P.GeometricBounds.L.LinearSyzygiesAndMatrixDetModIdeal
import P.GeometricBounds.D.DiscriminantIdealSquareCriterionProof
import P.GeometricBounds.P.PlaneIntersectionAndSyzygiesProof
import P.GeometricBounds.A.AckermannExplicitPlaneCurveHeightTransfer

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights

theorem plane_curve_reduction_steps : PlaneCurveReductionSteps where
  planeSyzygies := plane_intersection_and_syzygies
  bezoutIdentity2 := variable_power_bezout_identity2
  discriminant := exists_plane_discriminant
  squareCriterion := local_discriminant_estimate_proof
  smooth2 := archimedean_discriminant_grad_bound
  nodal := discriminant_lift_of_ideal_square
  curveData := branch_discriminant_of_ideal_square
  lowDegreePacking := curve_area_bound_proof
  curveEstimate := analytic_branch_eval_bound
  cellData2 := laurent_branch_properties
  position := smooth_point_frame_proof
  kernel := divisibility_of_branch_vanishing
  cech := cech_obstruction_of_normalized_branch
  planeModel := plane_model_of_cech_obstruction
  planeEstimate := branch_normality_and_denominators
  smoothness := smoothness_of_normal_filtration
  goodReduction3 := good_reduction_from_smooth_filtration
  good_reduction_almost_everywhere := good_reduction_from_filtrations
  pointed := pointed_curve_from_plane_curve
  coneEstimate := plane_height_of_point_height
  effective_height_results := explicit_bounds_reduction_proof

theorem grid_extension_and_elimination : DiscriminantExists ∧ GlobalLaurentParametrization ∧ PlaneHeightOfPointHeight ∧ ExplicitBoundsAndTwoVarietyInputs ∧ GoodReductionAlmostEverywhere := by
  have planeSyzygies : PlaneIntersectionAndSyzygies := plane_intersection_and_syzygies
  have bezoutIdentity2 : DeterminantIdealProperty := variable_power_bezout_identity2
  have discriminant : DiscriminantExists := exists_plane_discriminant planeSyzygies bezoutIdentity2
  have squareCriterion : DiscriminantIdealSquareCriterion := local_discriminant_estimate_proof
  have smooth2 : DiscriminantCoeffBound := archimedean_discriminant_grad_bound squareCriterion
  have nodal : NodalReductionOfDiscriminant := discriminant_lift_of_ideal_square squareCriterion
  have curveData : BranchDifferentialIntegrality := branch_discriminant_of_ideal_square squareCriterion
  have lowDegreePacking : CurveAreaBound := curve_area_bound_proof planeSyzygies
  have curveEstimate : ComplexBranchDifferentialBound := analytic_branch_eval_bound planeSyzygies lowDegreePacking
  have cellData2 : LaurentBranchProperties := laurent_branch_properties Genus2.LaurentFiltrations.gradedFamily
  have position : LocalPlaneBranchNormalization := smooth_point_frame_proof cellData2
  have kernel : DivisibilityOfBranchVanishing := divisibility_of_branch_vanishing planeSyzygies
  have cech : RegularFunctionBasisExists := cech_obstruction_of_normalized_branch cellData2 kernel
  have planeModel : PlaneModel2 := plane_model_of_cech_obstruction Genus2.LaurentFiltrations.gradedFamily cech
  have planeEstimate : BranchNormalityAndDenominators := branch_normality_and_denominators
    Genus2.LaurentFiltrations.gradedFamily cellData2 kernel planeModel
  have smoothness : SmoothnessOfNormalFiltration := smoothness_of_normal_filtration Genus2.LaurentFiltrations.gradedFamily
  have goodReduction3 : GoodReductionOfNormalFiltration := good_reduction_from_smooth_filtration Genus2.LaurentFiltrations.gradedFamily smoothness
  have good_reduction_almost_everywhere : GoodReductionAlmostEverywhere := good_reduction_from_filtrations Genus2.LaurentFiltrations.gradedFamily goodReduction3
  have pointed : GlobalLaurentParametrization := pointed_curve_from_plane_curve
    Genus2.LaurentFiltrations.gradedFamily cellData2 position planeModel planeEstimate smoothness goodReduction3
  have coneEstimate : PlaneHeightOfPointHeight := plane_height_of_point_height
    ArithmeticModel.height_base_change ArithmeticModel.finite_place_facts discriminant smooth2 nodal curveData curveEstimate
    pointed
  have effective_height_results : ExplicitBoundsAndTwoVarietyInputs := explicit_bounds_reduction_proof coneEstimate
  exact ⟨discriminant, pointed, coneEstimate, effective_height_results, good_reduction_almost_everywhere⟩

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
