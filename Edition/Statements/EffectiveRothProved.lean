/- Reading edition
First compare the explicit denominator threshold. Then compare the complete statement with
the type of the internal rational approximation result.
-/

import Statements.EffectiveRoth
import P.ExplicitBounds.A.AlgebraicRootApproximationThreshold

theorem EffectiveRothProof.definitions_eq :
    @EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold = @_root_.ArithBounds.RothTheorem2.rothLogDenominatorMultiplier :=
  rfl

theorem EffectiveRothProof.target_matches :
    EffectiveRoth.Statement = (type_of% @ArithBounds.RothTheorem2.effective_roth_approximation) :=
  rfl

theorem EffectiveRothProof.published_result : EffectiveRoth.Statement :=
  @ArithBounds.RothTheorem2.effective_roth_approximation
