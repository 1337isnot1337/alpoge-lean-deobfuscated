/- Reading edition
Assembles a sequence of intermediate stage packages from bundled descent hypotheses to
establish a uniform additive-shift predicate for genus g and n marked points whenever 2g +
n > 2.
-/

import P.Arithmetic.S.SmoothCurveHeightComparability
import P.Arithmetic.N.NormalizedDerivativeQuotients
import P.Arithmetic.U.UniformizerDerivativeResidues
import P.Arithmetic.M.MainBoundsForDisjointMarkedPoints
import P.Arithmetic.U.UltraproductRatioBoundTransfer
import P.Arithmetic.A.AtomwiseScaleBounds
import P.Arithmetic.C.ConstantLaurentCoefficientVanishing
import P.Arithmetic.Q.QuadraticSystemsForRegularFunctions
import P.Arithmetic.B.BoundedGeneratorsForUltraproductCores
import P.Arithmetic.S.SpecializedVanishingOrderBound
import P.Arithmetic.F.FiniteWitnessesForAdmissibleScales
import P.Arithmetic.P.PositiveGenusHeightRescaling
import P.Arithmetic.C.CompatibilityFromUniformHeightBounds
import P.Arithmetic.U.UniformizerLaurentExpansions
import P.Arithmetic.V.ValuationDominatedLinearForms
import P.Arithmetic.C.CoordinateDualForms
import P.Arithmetic.N.NodalSectionInterpolation
import P.Arithmetic.L.LaurentIntegralityOnComponents
import P.Arithmetic.U.UltraproductGrowthDataLifting
import P.Arithmetic.U.UltraproductDerivationTransfer
import P.Arithmetic.F.FixedDimensionUltraproductSubspaces
import P.Arithmetic.R.RationalCoordinateConsequences
import P.Arithmetic.G.GenusZeroLineHeightBounds
import P.Arithmetic.Q.QuadraticRecursionCoefficientBounds
import P.Arithmetic.L.LaurentCoefficientDescentAndScaling
import P.Arithmetic.T.TranslationOfLocalParameters
import P.Arithmetic.U.UltraproductCoreLocalData
import P.Arithmetic.P.PointSeparationBySinglePoleFunctions
import P.Arithmetic.E.EarlyMaximumForDifferentialCoefficients
import P.Arithmetic.P.PrincipalityFromLaurentExpansionLaws
import P.Arithmetic.R.ResidueVanishingOfDifferentials
import P.Arithmetic.R.RegularFunctionsAndMarkedIdeals
import P.Arithmetic.S.ScaledLaurentSupportAtAllDepths
import P.Arithmetic.L.LocalDerivationValuationBounds
import P.Arithmetic.H.HeightBoundsFromScaledFactorizations
import P.Arithmetic.L.LocalSystemFromBasicValuationData
import P.Arithmetic.V.ValuationComparisonForSelectedRatios

namespace ArithmeticCore.Pipeline

theorem smooth_curve_shifted_bound (h : HypDescent) : SmoothCurveData.DiscsOfWeil2 :=
  have c0 : Localization5.HypBase2 := ⟨h⟩
  have c1 : Localization5.HypWithSizeBound := ⟨c0, Localization5.size_bounds_of_valuation_maxima c0⟩
  have c2 : Localization5.HypWithHeightConstant := ⟨c1, Localization5.heights_statement_of_bound c1⟩
  have hVanishComp18 : Localization5.HypWithResidueLevel := ⟨c2, Localization5.coordinate_comparison_of_residues c2⟩
  have hVanishComp17 : Localization5.HypWithLocalCriterion := ⟨hVanishComp18, Localization5.valuation_comparison_of_join hVanishComp18⟩
  have hVanishComp6 : Localization5.HypWithCentreChoice := ⟨hVanishComp17, Localization5.valuation_center_of_proper_lift hVanishComp17⟩
  have hVanishComp9 : Localization5.HypWithGeneralPosition := ⟨hVanishComp6, Localization5.general_position_of_frame_relations hVanishComp6⟩
  have hVanishComp8 : Localization5.HypWithUpperEstimate := ⟨hVanishComp9, Localization5.valuation_comparison_of_gamma_tau hVanishComp9⟩
  have hVanishComp7 : Localization5.HypWithLogBound := ⟨hVanishComp8, Localization5.exists_bounded_admissible_log_width hVanishComp8⟩
  have hVanishComp15 : Localization5.WithSizeCriterion := ⟨hVanishComp7, Localization5.valuation_gradient_bound_of_gamma hVanishComp7⟩
  have hVanishComp10 : Localization5.HypWithComparison := ⟨hVanishComp15, Localization5.height_bound_of_valuation_restriction hVanishComp15⟩
  have hVanishComp12 : Localization5.HypWithAlgClosedTransfer := ⟨hVanishComp10, Localization5.is_alg_closed_ultraproduct hVanishComp10⟩
  have hVanishComp16 : Localization5.HypWithDerivationLimit := ⟨hVanishComp12, Localization5.exists_ultraproduct_derivation2 hVanishComp12⟩
  have hVanishComp2 : Localization5.HypWithSystemLimit := ⟨hVanishComp16, Localization5.ultraproduct_family_approximation hVanishComp16⟩
  have hVanishComp19 : Localization5.HypWithDegreeTheory := ⟨hVanishComp2, Localization5.degree_theory_of_smooth_charts hVanishComp2⟩
  have hVanishComp11 : Localization5.HypWithTraceDescent := ⟨hVanishComp19, Localization5.transcendence_of_nonzero_derivative hVanishComp19⟩
  have hVanishComp4 : Localization5.HypWithMatrixDescent := ⟨hVanishComp11, Localization5.descent_of_smooth_frame_comparison hVanishComp11⟩
  have hVanishComp3 : Localization5.WithDerivationTransfer := ⟨hVanishComp4, Localization5.exists_component_valuation_rings hVanishComp4⟩
  have hVanishComp : Localization5.HypWithBoundedness := ⟨hVanishComp3, Localization5.bounded_of_ultraproduct_comparison hVanishComp3⟩
  have hVanishComp5 : Localization5.HypWithInvariantPair := ⟨hVanishComp, Localization5.invariant_pair_of_image_extension hVanishComp⟩
  have hVanishComp14 : Localization5.HypWithCurveSystem := ⟨hVanishComp5, Localization5.curve_comparison_of_derivation_scale hVanishComp5⟩
  have hVanishComp13 : Localization5.FullHypotheses2 := ⟨hVanishComp14, Localization5.height_approximation_residue_vectors hVanishComp14⟩
  have h0 : CurveHeightHypotheses.BaseHypotheses2 := ⟨hVanishComp13⟩
  have h1 : CurveHeightHypotheses.WithExpansionLaw := ⟨h0, CurveHeightHypotheses.laurent_expansion_laws h0⟩
  have h2 : CurveHeightHypotheses.WithResidueVanishing := ⟨h1, CurveHeightHypotheses.residueVanishing_of_expansionLaw h1⟩
  have h3 : CurveHeightHypotheses.WithPoleRealization := ⟨h2, CurveHeightHypotheses.principality_of_expansion_laws h2⟩
  have h4 : CurveHeightHypotheses.WithLinearRelation := ⟨h3, CurveHeightHypotheses.valuation_dominated_linear_combination h3⟩
  have h5 : CurveHeightHypotheses.WithRecursionBounds := ⟨h4, CurveHeightHypotheses.quadraticRecursionBounds_holds h4⟩
  have hCurveComp23 : CurveHeightHypotheses.WithSystem := ⟨h5, CurveHeightHypotheses.system_of_basic_valuation_data h5⟩
  have h7 : CurveHeightHypotheses.WithFiniteGeneration := ⟨hCurveComp23, CurveHeightHypotheses.estimates_of_quadratic_systems hCurveComp23⟩
  have hCurveComp11 : CurveHeightHypotheses.WithMarkedLocalData := ⟨h7, CurveHeightHypotheses.local_parameter_result_of_basic_data h7⟩
  have hCurveComp : CurveHeightHypotheses.WithPointCount := ⟨hCurveComp11, CurveHeightHypotheses.count_of_goodReductionFiniteness hCurveComp11⟩
  have hCurveComp19 : CurveHeightHypotheses.WithExpansionValuation := ⟨hCurveComp, CurveHeightHypotheses.marked_expansion_of_coefficient_laws hCurveComp⟩
  have hCurveComp4 : CurveHeightHypotheses.WithPoleWitness := ⟨hCurveComp19, CurveHeightHypotheses.pole_construction_of_max_coeff hCurveComp19⟩
  have h12 : CurveHeightHypotheses.WithPoleScaling := ⟨hCurveComp4, CurveHeightHypotheses.main_estimate hCurveComp4⟩
  have h13 : CurveHeightHypotheses.WithGridBoundary := ⟨h12, CurveHeightHypotheses.algebraicIndependent h12⟩
  have hCurveComp12 : CurveHeightHypotheses.WithCoordDual := ⟨h13, CurveHeightHypotheses.coordDual_of_gridBoundary h13⟩
  have hCurveComp2 : CurveHeightHypotheses.WithEveryAtom := ⟨hCurveComp12, CurveHeightHypotheses.derivative_bound_holds hCurveComp12⟩
  have hCurveComp7 : CurveHeightHypotheses.WithMainBounds := ⟨hCurveComp2, CurveHeightHypotheses.main_bounds_of_marked_point_data hCurveComp2⟩
  have hCurveComp6 : CurveHeightHypotheses.WithSizeCriterion := ⟨hCurveComp7, CurveHeightHypotheses.valuation_comparison_of_extrema hCurveComp7⟩
  have hCurveComp16 : CurveHeightHypotheses.WithHeightBoundAtDim := ⟨hCurveComp6, CurveHeightHypotheses.height_bound_of_valuation_restriction hCurveComp6⟩
  have hCurveComp3 : CurveHeightHypotheses.WithPeriodRepresentation := ⟨hCurveComp16, CurveHeightHypotheses.period_representation_of_finite_data hCurveComp16⟩
  have hCurveComp18 : CurveHeightHypotheses.WithUltraproductCore := ⟨hCurveComp3, CurveHeightHypotheses.main_induction hCurveComp3⟩
  have h21 : CurveHeightHypotheses.WithKernelLocalData := ⟨hCurveComp18, CurveHeightHypotheses.local_data_of_point_valuation_transfer hCurveComp18⟩
  have hCurveComp5 : CurveHeightHypotheses.WithUltraproductGenus := ⟨h21, CurveHeightHypotheses.dimension_transfer_of_fixed_finrank h21⟩
  have h23 : CurveHeightHypotheses.WithSystemLift := ⟨hCurveComp5, CurveHeightHypotheses.lift_growth_data_to_factors hCurveComp5⟩
  have hCurveComp20 : CurveHeightHypotheses.WithDerivationTransfer := ⟨h23, CurveHeightHypotheses.derivationTransfer_of_systemLift h23⟩
  have hCurveComp13 : CurveHeightHypotheses.WithUniformBound := ⟨hCurveComp20, CurveHeightHypotheses.bounded_of_ultraproduct_comparison hCurveComp20⟩
  have hCurveComp14 : CurveHeightHypotheses.WithHeightRelation := ⟨hCurveComp13, CurveHeightHypotheses.residue_comparison_of_normalization hCurveComp13⟩
  have hCurveComp10 : CurveHeightHypotheses.WithHeightTransfer := ⟨hCurveComp14, CurveHeightHypotheses.height_bound_of_scaled_factorizations hCurveComp14⟩
  have hCurveComp21 : CurveHeightHypotheses.WithScaling := ⟨hCurveComp10, CurveHeightHypotheses.infinite_depth_scaling_of_support hCurveComp10⟩
  have hCurveComp22 : CurveHeightHypotheses.WithPointBounds := ⟨hCurveComp21, CurveHeightHypotheses.pointBounds_holds hCurveComp21⟩
  have hCurveComp17 : CurveHeightHypotheses.WithTwistedDisks := ⟨hCurveComp22, CurveHeightHypotheses.coefficient_comparison_of_base_change hCurveComp22⟩
  have h31 : CurveHeightHypotheses.WithDivisorHeight := ⟨hCurveComp17, CurveHeightHypotheses.positive_genus_ideal_bound hCurveComp17⟩
  have h32 : CurveHeightHypotheses.WithLineFamily := ⟨h31, CurveHeightHypotheses.line_family_estimates h31⟩
  have hCurveComp15 : CurveHeightHypotheses.WithRegularSubalgebra := ⟨h32, CurveHeightHypotheses.exists_marked_ideal_model h32⟩
  have hCurveComp9 : CurveHeightHypotheses.WithCombinedConsequences := ⟨hCurveComp15, CurveHeightHypotheses.genus_zero_model_holds hCurveComp15⟩
  have hCurveComp8 : CurveHeightHypotheses.FullHypotheses2 := ⟨hCurveComp9, CurveHeightHypotheses.product_compatibility_of_local_bounds hCurveComp9⟩
  CurveHeightHypotheses.compatibility_of_uniform_bounds hCurveComp8

end ArithmeticCore.Pipeline
