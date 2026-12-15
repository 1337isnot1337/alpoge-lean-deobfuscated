/- Reading edition
Assembles the component results on Čech acyclicity, descent, vanishing, base change,
resolutions and eventual flatness into the final flatness statement for quotients by
homogeneous ideals.
-/

module
public import P.AbelianHeights.E.EventualFlatnessAssembly
public import P.AbelianHeights.C.CechDifferentialSquareZero
public import P.AbelianHeights.C.CechDifferentialBounds
public import P.AbelianHeights.L.LaurentDifferentialBounds
public import P.AbelianHeights.C.ComplexDifferentialCompatibility
public import P.AbelianHeights.C.ConeHomotopyIdentity
public import P.AbelianHeights.C.CechHomotopyBounds
public import P.AbelianHeights.C.ConeComplexExactness
public import P.AbelianHeights.H.HomogeneousSupportedLift
public import P.AbelianHeights.S.SupportedLaurentExactness
public import P.AbelianHeights.C.CochainLiftFromPointwise
public import P.AbelianHeights.L.LaurentCycleLiftingStep
public import P.AbelianHeights.C.CechCochainSubtraction
public import P.AbelianHeights.G.GradedPiecesFreeFinite
public import P.AbelianHeights.G.GradedPieceMonomialBasis
public import P.AbelianHeights.G.GradedExactnessCriterion
public import P.AbelianHeights.F.FlatCokernelBaseChangeExactness
public import P.AbelianHeights.E.ExactnessBaseChangeFromFlatness
public import P.AbelianHeights.F.FlatBaseChangeExactness
public import P.AbelianHeights.E.ExactnessModuloNonzerodivisor
public import P.AbelianHeights.G.GradedCokernelBaseChange
public import P.AbelianHeights.G.GradedPieceFinitenessReduction
public import P.AbelianHeights.H.HomogeneousSyzygyMatrices
public import P.AbelianHeights.I.IteratedSyzygyResolution
public import P.AbelianHeights.F.FlatnessOfBoundedExactSequences
public import P.AbelianHeights.S.SupportedCokernelChartFlatness
public import P.AbelianHeights.C.CechTermsAndGradedCokernels
public import P.AbelianHeights.H.HomogeneousIdealGeneratorReduction
public import P.AbelianHeights.P.PresentationIdealBaseChange
public import P.AbelianHeights.C.CubeMonomialCechLifting
public import P.AbelianHeights.K.KoszulLiftCoordinateTransfer
public import P.AbelianHeights.E.EmptyVariableLiftProperty

@[expose] public section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

theorem cech_acyclicity : CechAcyclicitySmall.{u} :=
  cone_complex_exactness cone_homotopy_identity homotopy_preserves_bounds

theorem double_complex_descent : DoubleComplexDescent.{u} :=
  cech_exactness_assembly cechDiff_comp_self cechDiff_preserves_bounds
    complexDiff_preserves_bounds complexDiff_compatibility
    (cochainLift_of_pointwise supported_homogeneous_lift)
    (cycle_lift_of_local_exactness supported_exactness_of_polynomial supported_homogeneous_lift) cech_acyclicity

theorem cech_vanishing_below_card : CechVanishingBelowCard.{u} :=
  cech_vanishing_of_descent double_complex_descent cech_acyclicity cechDiff_preserves_bounds

theorem eventual_cech_vanishing : EventualCechVanishing.{u} := eventual_vanishing_of_bounded cech_vanishing_below_card

theorem uniform_cech_vanishing_baseChange : UniformCechVanishingBaseChange.{u} := uniform_vanishing_of_bounded cech_vanishing_below_card

theorem exactness_baseChange_of_flat : ExactnessBaseChangeOfFlat.{u} :=
  exactness_baseChange_of_flat2 gradedPiece_free_finite gradedPiece_baseChange graded_exactness_criterion
    flat_cokernel_exact_baseChange

theorem exactness_flat_baseChange : ExactnessFlatBaseChange.{u} :=
  flat_baseChange_preserves_exactness gradedPiece_baseChange graded_exactness_criterion

theorem exactness_mod_nonzerodivisor2 : ExactnessModNonzerodivisor.{u} := exactness_mod_nonzerodivisor

theorem cokernel_baseChange_iso : CokernelBaseChangeIso.{u} :=
  cokernel_baseChange_equiv gradedPiece_baseChange graded_exactness_criterion

theorem flat_cokernel_projective_finite : FlatCokernelProjective.{u} := graded_piece_finite_reduction gradedPiece_free_finite

theorem graded_resolution_exists : GradedResolutionExists.{u} :=
  exists_resolution_extending exists_homogeneous_syzygy_matrix

theorem eventually_flat_cokernel : EventuallyFlatCokernel.{u} :=
  eventually_flat_of_vanishing eventual_cech_vanishing flat_supportedGradedCokernel
    (graded_cokernel_flat flat_zero_of_bounded_exact)

theorem main_flatness_theorem : EventualCechLiftOfFlat :=
  main_flatness_of_components uniform_cech_vanishing_baseChange eventually_flat_cokernel
    (homogeneous_ideal_finiteness_reduction graded_resolution_exists) exactness_baseChange_of_flat presentation_baseChange
    cech_lift_from_resolution liftProperty_of_scalar_lift liftProperty_no_vars

end ArithmeticCore.AbelianHeights2.AlgebraicTools
