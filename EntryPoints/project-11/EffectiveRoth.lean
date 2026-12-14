import Statements.EffectiveRoth
import P.M45653

/-!
First compare the explicit denominator threshold. Then compare the complete statement with the type of the internal rational approximation result.

Source · project-11 · Statements.EffectiveRothProved · lines 1–13
-/

namespace ReadingEdition.EffectiveRothAdapter

open w403962.w926509 renaming
  w958262 → approximationBound,
  w943374 → sourceRothExplicitThreshold

theorem definitions_eq :
    @EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold = @sourceRothExplicitThreshold :=
  rfl

theorem target_eq :
    EffectiveRoth.Statement = (type_of% @approximationBound) :=
  rfl

theorem effectiveRoth : EffectiveRoth.Statement :=
  @approximationBound

end ReadingEdition.EffectiveRothAdapter
