/- Reading edition
The proof chooses a fivefold iterate as the computable coefficient bound and identifies
its evaluation at the sum of complexity and field degree with the second coefficient in
the height estimate outside infinite subgroup cosets. It verifies the Ackermann bound and
supplies the existence of addition laws.
-/

import Statements.EffectiveFaltingsDefinitions
import P.Arithmetic.I.IteratedJumpFaltingsBounds
import P.Arithmetic.A.AckermannBoundsForVojtaJumpTowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace AbcNumberFieldsTransfer

open ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2 ArithmeticCore.Effective.LogCotangent2 in
theorem degreeDependentBoundEqEvalAtSum (a : ℕ → ℕ) : growthValue a = fun g d => a (g + d) := rfl

theorem target_matches : EffectiveFaltings.AbelianSetting.OffCosetsWith (ArithmeticCore.V.Vojta.jump2^[5] ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst)
      (fun g d => ArithmeticCore.V.Vojta.jump2^[5] ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst (g + d)) ↔
    (type_of% @_root_.AbelianSetting2.importedExplicitOffCosetsBound) := by
  rw [degreeDependentBoundEqEvalAtSum]
  exact FaltingsCosetsBridge.offCosetsWithIff _ _

theorem fiveIteratesSatisfyEffectiveFaltingsBounds : EffectiveFaltings.StatementWith (ArithmeticCore.V.Vojta.jump2^[5] ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst) :=
  ⟨(ArithmeticCore.Effective.LogCotangent2.importedIteratedJumpProperties 5).1, target_matches.mpr _root_.AbelianSetting2.importedExplicitOffCosetsBound,
    fun b => ArithmeticCore.VojtaJumpTower.importedIteratedJumpAckermannBound 5 b⟩

theorem published_result : EffectiveFaltings.Statement :=
  ⟨⟨_, fiveIteratesSatisfyEffectiveFaltingsBounds⟩, FaltingsCosetsBridge.additionLawsExistIff.mpr _root_.AbelianSetting2.importedAdditionLawsExistProof⟩

end AbcNumberFieldsTransfer

end
