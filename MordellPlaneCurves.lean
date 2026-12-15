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

/-!
# Effective Mordell for Plane Curves: Complete Change of Model and Arithmetic Reduction

Proves the entire geometric half `change_of_model : ChangeOfModelProp` (`P.M00823` lines 20–23,
discharging all geometric ingredients from `P.M39105` through `P.M27072`, `P.M62953`, `P.M36400`,
`P.M70179`, `P.M70076`, `P.M17647`, `P.M64199`, `P.M82995`, `P.M57201`, `P.M96308`, and `P.M09888`)
unconditionally, and reduces the verbatim public statement `Statements.MordellPlaneCurves.Statement`
strictly to `ArithmeticHeightProp` (`mordell_plane_curves_of_arithmetic`).

On the arithmetic side (`MordellPlaneCurves.Arith.*`), also proves both Witt auxiliary-polynomial
existence inputs (`single_place_witt_auxiliary` and `product_witt_auxiliary`), the smooth plane
curve shear and height bounds and the superelliptic resultant bounds. The latter two
model reductions serve the separate corollaries in `P.M10611` from line 208 onward.

The cutoff and embedding reductions still require inputs. In particular, `P.M10611`
lines 62–143 use split prime-selection thresholds, the number-field bridge
(`P.M78569` line 17) and a model reduction with an additive threshold
(`P.M72736` line 8). The homogeneous estimate in `P.M95459` has a different dependence
on the thresholds. The public theorem below still assumes `ArithmeticHeightProp`.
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

end MordellPlaneCurvesReading
