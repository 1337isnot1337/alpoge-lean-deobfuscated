import Statements.AbcInequalityRationals
import P.Arithmetic.E.ExplicitAbcAndPrimeSelection

/-!
The radical, exponent and tower agree by definition. Upstream, `ArithmeticCore.rational_abc` takes the first projection of `PrimeBounds.abc_and_gap`. Here it proves the entire public statement.

Source · project-11 · Statements.AbcInequalityRationalsProved · lines 1–17
-/

namespace ReadingEdition.AbcInequalityRationalsAdapter

open ArithmeticCore renaming
  rational_abc → sourceRationalAbc
open StatementData renaming
  abcRadical → sourceNaturalRadical,
  AbcInequalityAt → sourceNaturalInequalityAt,
  expTower → sourceTower,
  RationalAbcInequality → sourceAbcInequality

set_option smartUnfolding false in
theorem definitions_eq :
    @AbcInequalityRationals.AbcStatement.naturalRadical = @sourceNaturalRadical ∧
    @AbcInequalityRationals.AbcStatement.NaturalInequalityAt = @sourceNaturalInequalityAt ∧
    @AbcInequalityRationals.AbcStatement.tower = @sourceTower ∧
    @AbcInequalityRationals.AbcStatement.AbcInequality = @sourceAbcInequality :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem target_eq :
    AbcInequalityRationals.Statement = (type_of% sourceRationalAbc) :=
  rfl

theorem rationalAbc : AbcInequalityRationals.Statement :=
  sourceRationalAbc

end ReadingEdition.AbcInequalityRationalsAdapter
