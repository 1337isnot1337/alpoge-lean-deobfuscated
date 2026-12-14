import Statements.EffectiveRidout
import P.M59793

/-!
The comparison includes both the coefficient norm and the explicit choice of bound in the Ridout estimate.

Source · project-03 · Statements.EffectiveRidoutProved · lines 1–17
-/

namespace ReadingEdition.EffectiveRidoutAdapter

open w439130.v447140 renaming
  w079463 → ridoutBound,
  v804937 → sourceCoefficientNorm,
  w990363 → sourceLogSum,
  w589546 → sourceRidoutBound,
  w066673 → sourceRidoutWith,
  w121076 → sourceRidoutExplicit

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
