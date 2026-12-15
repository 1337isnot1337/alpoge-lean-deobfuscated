/- Reading edition
The comparison includes both the coefficient norm and the explicit choice of bound in the
Ridout estimate.
-/

import Statements.EffectiveRidout
import P.Roth.E.ExplicitRidoutConstantBound

theorem EffectiveRidout2.definitions_eq :
    @EffectiveRidout.Arithmetic.Roth.coefficientNorm = @_root_.ArithmeticCore.Roth2.polynomialCoeffNorm ∧
    @EffectiveRidout.Arithmetic.Roth.logSum = @_root_.ArithmeticCore.Roth2.logSum2 ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutBound = @_root_.ArithmeticCore.Roth2.RidoutBound2 ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutWith = @_root_.ArithmeticCore.Roth2.RidoutWith2 ∧
    @EffectiveRidout.Arithmetic.Roth.ridoutExplicit = @_root_.ArithmeticCore.Roth2.ridoutExplicit2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem EffectiveRidout2.target_matches :
    EffectiveRidout.Statement = (type_of% @ArithmeticCore.Roth2.ridoutBound) :=
  rfl

theorem EffectiveRidout2.published_result : EffectiveRidout.Statement :=
  @ArithmeticCore.Roth2.ridoutBound
