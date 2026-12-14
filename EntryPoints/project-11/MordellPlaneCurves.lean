import Statements.MordellPlaneCurves
import P.M09518

/-!
Identify the height, place and genus conventions for plane models. The last equality checks the type of the imported bound.

Source · project-11 · Statements.MordellPlaneCurvesProved · lines 1–17
-/

namespace ReadingEdition.MordellPlaneCurvesAdapter

open w403962.w180618 renaming
  w921537 → planeCurveBound
open w351061 renaming
  ht → sourceAbsoluteLogHeight
open w439130.w845435 renaming
  w340002 → sourceAlgebraicNumbers,
  w877358 → sourcePlace,
  w541206 → sourceGenus,
  w650212 → sourceHasLargeHeight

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
