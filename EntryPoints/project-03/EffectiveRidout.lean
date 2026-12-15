import Statements.EffectiveRidout
import P.Roth.E.ExplicitRidoutConstantBound

/-!
The comparison includes both the coefficient norm and the explicit choice of bound in the Ridout estimate.

Source · project-03 · Statements.EffectiveRidoutProved · lines 1–17
-/

namespace ReadingEdition.EffectiveRidoutAdapter

open ArithmeticCore.Roth2 renaming
  ridout_with_explicit_constant → ridoutBound,
  integerPolynomialCoeffL1 → sourceCoefficientNorm,
  sumOfPrimeLogs → sourceLogSum,
  RidoutLocalProductBound → sourceRidoutBound,
  RidoutBoundWithConstant → sourceRidoutWith,
  explicitRidoutConstant → sourceRidoutExplicit

theorem definitions_eq :
    @EffectiveRidout.Arithmetic.Roth.coefficientNorm = @sourceCoefficientNorm ∧
    @EffectiveRidout.Arithmetic.Roth.logSum = @sourceLogSum ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutBound = @sourceRidoutBound ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutWith = @sourceRidoutWith ∧
    @EffectiveRidout.Arithmetic.Roth.ridoutExplicit = @sourceRidoutExplicit :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem target_eq :
    EffectiveRidout.Statement = (type_of% @ridoutBound) :=
  rfl

theorem effectiveRidout : EffectiveRidout.Statement :=
  @ridoutBound

end ReadingEdition.EffectiveRidoutAdapter
