import Statements.MordellPlaneCurves
import P.ExplicitBounds.P.PlaneCurveHeightOfGenusAtLeastTwo

/-!
The public predicate `HasLargeHeight` encodes irreducibility and genus at least two. The separate hypothesis on coefficient heights enters the bound for points.

Source · project-11 · Statements.MordellPlaneCurvesProved · lines 1–17
-/

namespace ReadingEdition.MordellPlaneCurvesAdapter

open ArithBounds.EffectiveMordell2 renaming
  plane_curve_max_height_bound → planeCurveBound
open StatementData renaming
  ht → sourceAbsoluteLogHeight
open ArithmeticCore.PlaneModel2 renaming
  AlgNumbers → sourceAlgebraicNumbers,
  FunctionFieldPlace → sourcePlace,
  Genus2 → sourceGenus,
  IrreducibleWithGenusAtLeastTwo → sourceIrreducibleOfGenusAtLeastTwo

theorem definitions_eq :
    @MordellPlaneCurves.AbcStatement.absoluteLogHeight = @sourceAbsoluteLogHeight ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers = @sourceAlgebraicNumbers ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Place = @sourcePlace ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Genus = @sourceGenus ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight = @sourceIrreducibleOfGenusAtLeastTwo :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem target_eq :
    MordellPlaneCurves.Statement = (type_of% @planeCurveBound) :=
  rfl

theorem mordellPlaneCurves : MordellPlaneCurves.Statement :=
  @planeCurveBound

end ReadingEdition.MordellPlaneCurvesAdapter
