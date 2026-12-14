import Statements.EffectiveMordellSharp
import P.M83497

/-!
After matching the place, genus and height conventions, pair the Mordell and Siegel results.

Source · project-06 · Statements.EffectiveMordellSharpProvedB · lines 1–23
-/

namespace ReadingEdition.EffectiveMordellSharpBAdapter

open w439130.w660845.w517469 renaming
  w538457 → mordellProof,
  w499241 → siegelProof,
  w093581 → sourceFieldTerm,
  w092545 → sourceMordell,
  w137641 → sourceSiegel
open w351061 renaming
  ht → sourceAbsoluteLogHeight
open w439130.w845435 renaming
  w877358 → sourcePlace,
  w541206 → sourceGenus,
  w650212 → sourceHasLargeHeight
open w439130.w660845 renaming
  w830753 → sourceType'

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem sourceAbsoluteLogHeight_eq : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @sourceAbsoluteLogHeight := rfl
theorem sourcePlace_eq : @EffectiveMordellSharp.Arithmetic.PlaneModel.Place = @sourcePlace := rfl
theorem sourceGenus_eq : @EffectiveMordellSharp.Arithmetic.PlaneModel.Genus = @sourceGenus := rfl
theorem sourceHasLargeHeight_eq : @EffectiveMordellSharp.Arithmetic.PlaneModel.HasLargeHeight = @sourceHasLargeHeight := rfl
theorem sourceType'_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.Type' = @sourceType' := rfl
theorem sourceFieldTerm_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm = @sourceFieldTerm := rfl
theorem sourceMordell_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell = @sourceMordell := rfl
theorem sourceSiegel_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel = @sourceSiegel := rfl

theorem target_eq : EffectiveMordellSharp.AllDegrees = (sourceMordell ∧ sourceSiegel) := rfl

theorem allDegreesMordell : EffectiveMordellSharp.AllDegrees := Eq.mpr target_eq (⟨mordellProof, siegelProof⟩ : sourceMordell ∧ sourceSiegel)

end ReadingEdition.EffectiveMordellSharpBAdapter
