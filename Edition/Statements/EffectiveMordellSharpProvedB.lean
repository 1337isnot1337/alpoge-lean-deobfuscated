/- Reading edition
After matching the place, genus and height conventions, pair the Mordell and Siegel
results.
-/

import Statements.EffectiveMordellSharp
import P.Arithmetic.S.SiegelBoundFromThreeHeightInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Arithmetic5

theorem source_eq2 : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.StatementData.ht := rfl
theorem evaluation_eq : @EffectiveMordellSharp.Arithmetic.PlaneModel.Place = @_root_.ArithmeticCore.PlaneModel2.FunctionFieldPlace := rfl
theorem statement_eq : @EffectiveMordellSharp.Arithmetic.PlaneModel.Genus = @_root_.ArithmeticCore.PlaneModel2.Genus2 := rfl
theorem statement_eq_root : @EffectiveMordellSharp.Arithmetic.PlaneModel.HasLargeHeight = @_root_.ArithmeticCore.PlaneModel2.IsIrreduciblePlaneModelOfGenusAtLeastTwo := rfl
theorem source_type_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.Type' = @_root_.ArithmeticCore.EffectiveDiophantineBounds.sourceTypePrime := rfl
theorem source_term_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm = @_root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceFieldTerm := rfl
theorem source_curve_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell = @_root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceMordell := rfl
theorem siegel_eq_source : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel = @_root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceSiegel := rfl

theorem target_matches : EffectiveMordellSharp.AllDegrees = (_root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceMordell ∧ _root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceSiegel) := rfl

theorem published_result : EffectiveMordellSharp.AllDegrees := Eq.mpr target_matches (⟨_root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.mordellProof, _root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.siegelProof⟩ : _root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceMordell ∧ _root_.ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.sourceSiegel)

end Arithmetic5
