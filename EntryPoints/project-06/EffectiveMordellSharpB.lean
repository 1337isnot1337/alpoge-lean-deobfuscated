import Statements.EffectiveMordellSharp
import P.Arithmetic.S.SiegelBoundFromThreeHeightInputs

/-!
Pair the Mordell and Siegel bounds for all degrees. The public predicate `HasLargeHeight` encodes irreducibility and genus at least two.

Source · project-06 · Statements.EffectiveMordellSharpProvedB · lines 1–23
-/

namespace ReadingEdition.EffectiveMordellSharpBAdapter

open ArithmeticCore.EffectiveDiophantineBounds.SourceBounds (mordellProof siegelProof sourceFieldTerm)
open ArithmeticCore.EffectiveDiophantineBounds.SourceBounds (sourceMordell sourceSiegel)
open StatementData renaming
  ht → sourceAbsoluteLogHeight
open ArithmeticCore.PlaneModel2 renaming
  FunctionFieldPlace → sourcePlace,
  Genus2 → sourceGenus,
  IrreducibleWithGenusAtLeastTwo → sourceIrreducibleOfGenusAtLeastTwo
open ArithmeticCore.EffectiveDiophantineBounds renaming
  sourceTypePrime → sourceType'

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem sourceAbsoluteLogHeight_eq : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @sourceAbsoluteLogHeight := rfl
theorem sourcePlace_eq : @EffectiveMordellSharp.Arithmetic.PlaneModel.Place = @sourcePlace := rfl
theorem sourceGenus_eq : @EffectiveMordellSharp.Arithmetic.PlaneModel.Genus = @sourceGenus := rfl
theorem planeModelHypothesis_eq : @EffectiveMordellSharp.Arithmetic.PlaneModel.HasLargeHeight = @sourceIrreducibleOfGenusAtLeastTwo := rfl
theorem sourceType'_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.Type' = @sourceType' := rfl
theorem sourceFieldTerm_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm = @sourceFieldTerm := rfl
theorem sourceMordell_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell = @sourceMordell := rfl
theorem sourceSiegel_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel = @sourceSiegel := rfl

theorem target_eq : EffectiveMordellSharp.AllDegrees = (sourceMordell ∧ sourceSiegel) := rfl

theorem allDegreesMordellAndSiegel : EffectiveMordellSharp.AllDegrees := Eq.mpr target_eq (⟨mordellProof, siegelProof⟩ : sourceMordell ∧ sourceSiegel)

end ReadingEdition.EffectiveMordellSharpBAdapter
