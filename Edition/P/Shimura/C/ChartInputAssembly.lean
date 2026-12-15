/- Reading edition
Establishes the chart existence input from the main bundle and states that the listed
analytic and definability inputs together yield the assembled local conclusion.
-/

import P.Shimura.P.ProportionalityAndAnalyticSections
import P.Siegel.U.UniformizationCoveringSections
import P.Siegel.S.SolutionCoverOfMatchedLocus
import P.Siegel.L.LocalSolutionViaImplicitFunction
import P.Siegel.C.CompactFundamentalSetForSolutions
import P.Siegel.L.LocalBranchesCoverSolutions
import P.Siegel.A.AnalyticSectionThroughClosedSet
import P.Siegel.S.SiegelPointComplexStructure
import P.Siegel.S.SiegelSpaceActionWellDefined
import P.Siegel.S.SiegelActionCocycle
import P.Siegel.S.SiegelDomainAnalyticity
import P.MixedShimura.U.UpperHalfPlaneMatrixGrowthEstimates
import P.MixedShimura.S.SymplecticImaginaryPartEstimates
import P.MixedShimura.F.FiniteAnalyticLiftsOfInvariantValues

set_option autoImplicit false
namespace MixedShimura3.LocalUniformization
open Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization
theorem anchor (a : OptimalSubvarietyInputs) : AnalyticUniformizationInputs :=
  have hLowerAux := action_cocycle_from_calculus place_extension
  have hLower := matrix_growth_of_half_plane_bounds complex_structure_of_siegel_point siegel_action_properties (siegel_analyticity_proof place_extension complex_structure_of_siegel_point siegel_action_properties) schwarz_pick_upper_half_plane_proof
  have hAuxResult := matched_implicit_function_proof analytic_implicit_root_proof inverse_function_theorem_proof
  have hEst := local_branches_cover_proof hAuxResult matched_compact_fundamental_set
  have hAppl := SymplecticGrowth.growth_estimate_of_matrix_bounds a.l.hSymmetricInput hLower
  ⟨hLowerAux, schwarz_pick_upper_half_plane_proof, hLower, ground_chart_assembly a.G.f.hLTwo a.l.hOptimalInput a.l.hSymmetricInput a.l.hMFourth a.l.hMatrixInput hLowerAux a.b.hMLeB2 a.b.hDepth8 MixedShimura2.AnalyticUniformization.P.nonvanishing_locus_preconnected theta_ratio_closure a.hMax2, hAppl,
    admissible_algebra_implication a.b.hB1 MixedShimura2.AnalyticUniformization.P.nonvanishing_locus_preconnected a.hMax2 (SymplecticGrowth.estimate_of_level_and_lift_inputs a.G.f.hSecondAux2 siegel_action_properties hLowerAux) hAppl (MixedShimura2.AnalyticUniformization.P.algebraic_of_invariant_analytic transcendence_basis_exists radical_polynomial_family_exists inverse_function_theorem_proof
      (matched_locus_is_cover hLowerAux hAuxResult hEst) zariski_closure_fibre_lift_proof Siegel2.AnalyticUniformization.R.binaryField_holds (analytic_section_through_closed_set polynomial_complement_connected_proof hEst) MixedShimura2.AnalyticUniformization.P.exists_root_of_pow_eq (MixedShimura2.AnalyticUniformization.P.polynomial_relation_of_finite_lifts hLowerAux polynomial_complement_connected_proof
        (MixedShimura2.AnalyticUniformization.P.lift_condition_of_analytic_inputs hLowerAux (Siegel2.AnalyticUniformization.H.lift_extends hLowerAux (Siegel2.AnalyticUniformization.H.uniformization_holds2 hLowerAux))) (MixedShimura2.AnalyticUniformization.P.embed2 polynomial_complement_connected_proof)))⟩
theorem boundedDenominator_holds3 (a : OptimalSubvarietyInputs) : invariantCoordinateExtension := PureShimura2.FunctionalTranscendence.P.boundedDenominator_holds3 a.G.f.hMonomialLift
theorem assembly_of_chart_inputs (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) : FormCharacterization → frameTransportUnderBasisChange → LocalFinitenessOfTranslates → ProductModelAndOrbitCriterion → CoordinateComparisonAndActionGraphs → SliceSubvarietyAndDimension → embeddingDomainCorrespondence → domainAutomorphismProperties → formClosureAndSeparation → ThetaHeightBoundOfGeneratingSet → polynomialFrameExists → linearPeriodDecomposition → FormClosedImpliesCoordinateClosed := chart_assembly a y (anchor a)
end MixedShimura3.LocalUniformization
