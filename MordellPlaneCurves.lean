import MordellPlaneCurves.Basic
import MordellPlaneCurves.Transfer
import MordellPlaneCurves.Reduction
import MordellPlaneCurves.PoleClearing
import MordellPlaneCurves.BranchLocus
import MordellPlaneCurves.ModelAssembly
import MordellPlaneCurves.FunctionFieldPlaces
import MordellPlaneCurves.DiffOpPolyApprox
import MordellPlaneCurves.FunctionFieldDivisors
import MordellPlaneCurves.FunctionFieldMorphisms
import MordellPlaneCurves.ValuationCore
import MordellPlaneCurves.DerivativeExpansion
import MordellPlaneCurves.HouseBounds
import MordellPlaneCurves.AlgRelHelpers1
import MordellPlaneCurves.AlgRelHelpers2
import MordellPlaneCurves.AlgebraicRelation
import MordellPlaneCurves.GoodElementHelpers
import MordellPlaneCurves.GoodElementReduction
import MordellPlaneCurves.IntegralModelHelpers1
import MordellPlaneCurves.IntegralModelHelpers2
import MordellPlaneCurves.IntegralModelExistence
import MordellPlaneCurves.LocalSeriesCore
import MordellPlaneCurves.RiemannRochBaseA
import MordellPlaneCurves.RiemannRochBaseB
import MordellPlaneCurves.RiemannRochAssembly
import MordellPlaneCurves.GenusDerivative
import MordellPlaneCurves.ModelRamification
import MordellPlaneCurves.Arith.PolynomialHeights
import MordellPlaneCurves.Arith.NumberFieldHeights
import MordellPlaneCurves.Arith.WeightedHomogeneous
import MordellPlaneCurves.Arith.ModelSpecs
import MordellPlaneCurves.Arith.WronskianBounds
import MordellPlaneCurves.Arith.ResultantBounds
import MordellPlaneCurves.Arith.WittModelSpecs
import MordellPlaneCurves.Arith.WeightedBivariate
import MordellPlaneCurves.Arith.WittDepthTwo
import MordellPlaneCurves.Arith.SmoothPlaneShear
import MordellPlaneCurves.Arith.SmoothPlaneForms
import MordellPlaneCurves.Arith.SmoothPlaneHeights
import MordellPlaneCurves.Arith.ModelNormalization
import MordellPlaneCurves.Arith.DepthTwoCalculus
import MordellPlaneCurves.Arith.WeightedRemainder
import MordellPlaneCurves.Arith.CharPModelCore
import MordellPlaneCurves.Arith.RemainderDimension
import MordellPlaneCurves.Arith.WittEmbeddingBridge
import MordellPlaneCurves.Arith.ExplicitCutoffs
import MordellPlaneCurves.Arith.TowerComputability
import MordellPlaneCurves.Arith.CharPApproximation
import MordellPlaneCurves.Arith.SinglePlaceAuxiliary
import MordellPlaneCurves.Arith.NumberFieldBasis
import MordellPlaneCurves.Arith.IntegralClearing
import MordellPlaneCurves.Arith.CurveModelReductions
import MordellPlaneCurves.Arith.GoodPrimes
import MordellPlaneCurves.Arith.NumberFieldBridge
import MordellPlaneCurves.Arith.ExponentAccounting
import MordellPlaneCurves.Arith.ArithmeticAssembly
import MordellPlaneCurves.Arith.NumberFieldIntegralBasis
import MordellPlaneCurves.Arith.NumberFieldWittLift
import MordellPlaneCurves.Arith.NumberFieldPrimeBridge
import RationalAbc.UniformTransfer.Assembly

/-!
# Effective Mordell for plane curves via two prime-selection cutoffs

The geometry supplies `change_of_model` (P.M00823, lines 20–23).
On the arithmetic side we assemble the number-field bridge, an integral
witness, the good-prime estimates and the pointwise transfer. These turn
the split preliminary selection statement into `ArithmeticHeightProp`.

The remaining input to the three height theorems is
`Arith.SplitPreliminarySelectionProp` (P.M10611, lines 62–74).
It uses distinct additive and multiplicative thresholds. Keeping them
separate is essential to the final exponents. The corresponding archived
arguments for the general, superelliptic and smooth cases appear in
P.M10611, lines 167–192, 208–233 and 235–267.
-/

noncomputable section

namespace MordellPlaneCurvesReading

-- Project 11 · P.M09518 · lines 6–14 · adapted
/-- Top-level reduction from `ChangeOfModelProp` and `ArithmeticHeightProp` to the
public Effective Mordell statement for plane curves `MordellPlaneCurvesStatement`. -/
theorem mordell_plane_curves_of_model_and_arithmetic
    (hModel : ChangeOfModelProp) (hArith : ArithmeticHeightProp) :
    MordellPlaneCurvesStatement := by
  intro δ K _ _ i G η hδ hG hη x y h
  have both := coordinate_height_bound_of_model_and_arithmetic hModel hArith
    _ δ K i G η rfl hδ hG hη ![x, y] h
  exact max_le (both 0) (both 1)

/-- Reduction from the five geometric ingredients and `ArithmeticHeightProp` to the public
`MordellPlaneCurvesStatement`, discharging `ResultantDegreeBoundProp` and
`ChangeOfModelReductionProp`. -/
theorem mordell_plane_curves_of_geometry_and_arithmetic
    (hInt : IntegralModelExistenceProp)
    (hRam : ModelRamificationProp)
    (hGood : GoodElementExistenceProp)
    (hRel : AlgebraicRelationProp)
    (hGen : GenusDerivativeProp)
    (hArith : ArithmeticHeightProp) :
    MordellPlaneCurvesStatement :=
  mordell_plane_curves_of_model_and_arithmetic
    (weighted_model_of_auxiliary_results hInt hRam hGood hRel hGen data_of_norm_denominator_bound)
    hArith

-- Project 11 · P.M00823 · lines 20–23
/-- Unconditional geometric change of model (`ChangeOfModelProp`), assembling all geometric
modules of `P.M00823` without remaining geometric hypotheses. -/
theorem change_of_model : ChangeOfModelProp :=
  weighted_model_of_auxiliary_results
    integral_model_existence
    model_ramification
    (good_element_reduction
      function_field_over_places
      derivative_expansion
      (pole_clearing_of_local_derivative derivative_expansion)
      model_ramification
      diff_op_poly_approx)
    algebraic_relation
    genus_derivative
    data_of_norm_denominator_bound

-- Project 11 · P.M00823 · lines 25–69 and P.M09518 · lines 6–14 · adapted
/-- Complete reduction of the verbatim public `MordellPlaneCurvesStatement` strictly to
`ArithmeticHeightProp`, discharging the entire geometric half `ChangeOfModelProp`. -/
theorem mordell_plane_curves_of_arithmetic (hArith : ArithmeticHeightProp) :
    MordellPlaneCurvesStatement :=
  mordell_plane_curves_of_model_and_arithmetic change_of_model hArith

-- Project 11 · P.M81657 · lines 60–61
/-- Unconditional single-place char-`p` Witt auxiliary polynomial existence (`P.M65318` + `P.M26163`). -/
theorem single_place_witt_auxiliary : Arith.SinglePlaceWittAuxiliaryProp :=
  Arith.singlePlaceWittAuxiliary_of_depthTwoNonvanishing Arith.depthTwoNonvanishing_holds

/-- Unconditional number-field witness reduction (`P.M21353`, `P.M17409`, `P.M38393`), combining
the integral witness dichotomy and the characteristic-`p` good-prime avoidance estimates. -/
theorem number_field_witness_reduction : Arith.NumberFieldWitnessReductionProp where
  dichotomy := Arith.exists_fiveVar_integral_witness_or_height_bound
  charPAvoidance := Arith.exists_good_prime_fieldModelData
  fiveVarAvoidance := Arith.exists_good_prime_model_reduction

-- Project 11 · P.M10611 · lines 167–192
/-- Derive `ArithmeticHeightProp` from `Arith.SplitPreliminarySelectionProp` using
the proofs of `NumberFieldBridgeProp` (`P.M78569`), `IntegralReductionBoundProp` (`P.M72736` +
`P.M21353`), and `RationalAbcReading.UniformTransfer.PointwiseTransfer`. -/
theorem arithmetic_height_of_split_preliminary
    (hPrelim : Arith.SplitPreliminarySelectionProp) :
    ArithmeticHeightProp :=
  Arith.arithmetic_height_of_witness_bridge_and_selection
    Arith.number_field_bridge
    number_field_witness_reduction
    RationalAbcReading.UniformTransfer.pointwise_transfer_holds
    hPrelim

-- Project 11 · P.M09518 · lines 6–14, P.M00823, and P.M10611 · adapted
/-- Apply the arithmetic height estimate and the geometric change of model to both
coordinates of the plane curve. The explicit input supplies the two different thresholds
in the preliminary selection estimate. -/
theorem mordell_plane_curves_of_split_preliminary
    (hPrelim : Arith.SplitPreliminarySelectionProp) :
    MordellPlaneCurvesStatement :=
  mordell_plane_curves_of_arithmetic (arithmetic_height_of_split_preliminary hPrelim)

-- Project 11 · P.M10611 · lines 208–233
/-- Complete reduction of the explicit superelliptic curve height bound (`P.M10611.w604577`)
strictly to `Arith.SplitPreliminarySelectionProp`. -/
theorem superelliptic_height_bound_of_split_preliminary
    (hPrelim : Arith.SplitPreliminarySelectionProp) :
    Arith.SuperellipticHeightBoundProp :=
  Arith.superellipticHeightBound_of_arithmetic (arithmetic_height_of_split_preliminary hPrelim)

-- Project 11 · P.M10611 · lines 235–267
/-- Complete reduction of the explicit smooth plane curve height bound (`P.M10611.w205797`)
strictly to `Arith.SplitPreliminarySelectionProp`. -/
theorem smooth_plane_height_bound_of_split_preliminary
    (hPrelim : Arith.SplitPreliminarySelectionProp) :
    Arith.SmoothPlaneHeightBoundProp :=
  Arith.smoothPlaneHeightBound_of_arithmetic (arithmetic_height_of_split_preliminary hPrelim)

end MordellPlaneCurvesReading
