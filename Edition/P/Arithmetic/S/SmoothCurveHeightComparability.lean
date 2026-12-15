/- Reading edition
Chains successive intermediate hypothesis packages to prove uniform additive comparability
between real invariants associated to two schemes of data on pointed smooth curves over
number fields when 2g + m > 2.
-/

import P.Arithmetic.M.MaximalCoordinateValuationBounds
import P.Arithmetic.W.WeightedProjectiveHeightComparison
import P.Arithmetic.R.ResidueScalingAndCoordinateComparison
import P.Arithmetic.V.ValuationJoiningWithTranscendence
import P.Arithmetic.P.ProperLiftsAndValuationCenters
import P.Arithmetic.F.FrameCrossProductsAndValuationMaxima
import P.Arithmetic.V.ValuationComparisonFromTwoScales
import P.Arithmetic.N.NodalDerivationValuationEstimate
import P.Arithmetic.A.AffineGeneratorsAndDerivativeBounds
import P.Arithmetic.H.HeightBoundsByValuationRestriction
import P.Arithmetic.A.AlgebraicClosureOfUltraproductFields
import P.Arithmetic.U.UltraproductDerivationConstruction
import P.Arithmetic.U.UltraproductFamilyPointTransfer
import P.Arithmetic.D.DegreeTheoryFromSmoothCharts
import P.Arithmetic.T.TranscendenceFromNonzeroDerivative
import P.Arithmetic.S.SmoothFramesAndDifferentialDescent
import P.Arithmetic.U.UltraproductValuationRingTransfer
import P.Arithmetic.U.UltraproductCoordinateBounds
import P.Arithmetic.C.CurvePointCentersAndImageExtension
import P.Arithmetic.C.CurveDerivationsAndFrameValuations
import P.Arithmetic.S.SpecializationOfProjectiveCoordinates
import P.Arithmetic.D.DerivationRatiosAndHeightCompatibility

namespace ArithmeticCore.Pipeline
open Localization5

theorem smooth_curve_comparable (h : HypDescent) : SmoothCurveData.Comparable2 :=
  have h0 : HypBase2 := ⟨h⟩
  have h1 : HypWithSizeBound := ⟨h0, size_bounds_of_valuation_maxima h0⟩
  have h2 : HypWithHeightConstant := ⟨h1, heights_statement_of_bound h1⟩
  have h3 : HypWithResidueLevel := ⟨h2, coordinate_comparison_of_residues h2⟩
  have h4 : HypWithLocalCriterion := ⟨h3, valuation_comparison_of_join h3⟩
  have h5 : HypWithCentreChoice := ⟨h4, valuation_center_of_proper_lift h4⟩
  have hChainBase : HypWithGeneralPosition := ⟨h5, general_position_of_frame_relations h5⟩
  have h7 : HypWithUpperEstimate := ⟨hChainBase, valuation_comparison_of_gamma_tau hChainBase⟩
  have hPreGrowth : HypWithLogBound := ⟨h7, exists_bounded_admissible_log_width h7⟩
  have hGrowth : WithSizeCriterion := ⟨hPreGrowth, valuation_gradient_bound_of_gamma hPreGrowth⟩
  have hGrowthAux : HypWithComparison := ⟨hGrowth, height_bound_of_valuation_restriction hGrowth⟩
  have hAuxNext : HypWithAlgClosedTransfer := ⟨hGrowthAux, is_alg_closed_ultraproduct hGrowthAux⟩
  have h12 : HypWithDerivationLimit := ⟨hAuxNext, exists_ultraproduct_derivation2 hAuxNext⟩
  have h13 : HypWithSystemLimit := ⟨h12, ultraproduct_family_approximation h12⟩
  have hPrePowLe : HypWithDegreeTheory := ⟨h13, degree_theory_of_smooth_charts h13⟩
  have hPowLe : HypWithTraceDescent := ⟨hPrePowLe, transcendence_of_nonzero_derivative hPrePowLe⟩
  have hSixteenLe : HypWithMatrixDescent := ⟨hPowLe, descent_of_smooth_frame_comparison hPowLe⟩
  have hNumericalBound : WithDerivationTransfer := ⟨hSixteenLe, exists_component_valuation_rings hSixteenLe⟩
  have hPowBound : HypWithBoundedness := ⟨hNumericalBound, bounded_of_ultraproduct_comparison hNumericalBound⟩
  have hPowBoundNext : HypWithInvariantPair := ⟨hPowBound, invariant_pair_of_image_extension hPowBound⟩
  have hPowChain : HypWithCurveSystem := ⟨hPowBoundNext, curve_comparison_of_derivation_scale hPowBoundNext⟩
  have h21 : FullHypotheses2 := ⟨hPowChain, height_approximation_residue_vectors hPowChain⟩
  compatibility_of_uniform_bounds h21

end ArithmeticCore.Pipeline
