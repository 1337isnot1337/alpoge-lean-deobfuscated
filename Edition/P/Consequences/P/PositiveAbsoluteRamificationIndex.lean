/- Reading edition
Proves that the ramification index over ℚ of every height one prime in the ring of
integers of a number field is positive.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisData

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField

theorem relative_ramification_index_pos {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    0 < relativeRamificationIndex (F := ℚ) w := by
  exact Ideal.ramificationIdx_pos w.asIdeal (𝓞 ℚ)

end ArithmeticResults.DegreeTheory
