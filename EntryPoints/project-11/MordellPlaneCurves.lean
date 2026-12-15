import Statements.MordellPlaneCurves
import P.ExplicitBounds.P.PlaneCurveHeightOfGenusAtLeastTwo

/-!
Identify the height, place and genus conventions for plane models. The last equality checks the type of the imported bound.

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
  IrreducibleWithGenusAtLeastTwo → sourceHasLargeHeight

theorem definitions_eq :
    @MordellPlaneCurves.AbcStatement.absoluteLogHeight = @sourceAbsoluteLogHeight ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers = @sourceAlgebraicNumbers ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Place = @sourcePlace ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Genus = @sourceGenus ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight = @sourceHasLargeHeight :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem target_eq :
    MordellPlaneCurves.Statement = (type_of% @planeCurveBound) :=
  rfl

theorem mordellPlaneCurves : MordellPlaneCurves.Statement :=
  @planeCurveBound

end ReadingEdition.MordellPlaneCurvesAdapter
