import Statements.AbcInequalityRationals
import P.M51623

/-!
The same radical, exponent and tower occur in the internal and public formulations. The proof of the inequality is the first projection of a pair of bounds.

Source · project-11 · Statements.AbcInequalityRationalsProved · lines 1–17
-/

namespace ReadingEdition.AbcInequalityRationalsAdapter

open w439130 renaming
  w398142 → rationalBound
open w351061 renaming
  w856042 → sourceNaturalRadical,
  w481361 → sourceNaturalInequalityAt,
  w719260 → sourceTower,
  w773498 → sourceAbcInequality

set_option smartUnfolding false in
theorem definitions_eq :
    @AbcInequalityRationals.AbcStatement.naturalRadical = @sourceNaturalRadical ∧
    @AbcInequalityRationals.AbcStatement.NaturalInequalityAt = @sourceNaturalInequalityAt ∧
    @AbcInequalityRationals.AbcStatement.tower = @sourceTower ∧
    @AbcInequalityRationals.AbcStatement.AbcInequality = @sourceAbcInequality :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem target_eq :
    AbcInequalityRationals.Statement = (type_of% rationalBound) :=
  rfl

theorem rationalAbc : AbcInequalityRationals.Statement :=
  rationalBound

end ReadingEdition.AbcInequalityRationalsAdapter
