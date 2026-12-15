import MordellPlaneCurves.Basic
import MordellPlaneCurves.Transfer
import MordellPlaneCurves.Reduction
import MordellPlaneCurves.PoleClearing
import MordellPlaneCurves.BranchLocus
import MordellPlaneCurves.ModelAssembly
import MordellPlaneCurves.Arith.PolynomialHeights
import MordellPlaneCurves.Arith.NumberFieldHeights
import MordellPlaneCurves.Arith.WeightedHomogeneous

/-!
# Conditional reductions for effective Mordell on plane curves

The first reduction uses a change of model and an arithmetic height bound.
The second constructs the change of model from five geometric hypotheses,
proving the resultant-degree step internally. Both require `ArithmeticHeightProp`.
The five geometric hypotheses and the arithmetic height bound remain inputs
to this library. The arithmetic lemmas in `Arith` support further work.

The upstream proof constructs the good differential element in P.M00823
lines 20–23. Here `GoodElementExistenceProp` is an input. The pole-clearing
lemma supplies one step towards the upstream construction.

Reading edition of project 11, P.M09518 lines 6–14, P.M00823 lines 25–69,
P.M10611 lines 19–28, 36–59 and 194–206, P.M39105, P.M57201, P.M96308,
P.M09888, P.M97649, P.M10993 and Statements.MordellPlaneCurves.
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

/-- Reduction from the remaining five geometric ingredients (`IntegralModelExistenceProp`,
`ModelRamificationProp`, `GoodElementExistenceProp`, `AlgebraicRelationProp`,
`GenusDerivativeProp`) and `ArithmeticHeightProp` to the public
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

end MordellPlaneCurvesReading
