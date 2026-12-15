/- Reading edition
The same radical, exponent and tower occur in the internal and public formulations. The
proof of the inequality is the first projection of a pair of bounds.
-/

import Statements.AbcInequalityRationals
import P.Arithmetic.E.ExplicitAbcAndPrimeSelection

set_option smartUnfolding false in
theorem AbcProof.definitions_eq :
    @AbcInequalityRationals.AbcStatement.naturalRadical = @_root_.StatementData.abcRadical ∧
    @AbcInequalityRationals.AbcStatement.NaturalInequalityAt = @_root_.StatementData.AbcInequalityAt ∧
    @AbcInequalityRationals.AbcStatement.tower = @_root_.StatementData.expTower ∧
    @AbcInequalityRationals.AbcStatement.AbcInequality = @_root_.StatementData.RationalAbcInequality :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem AbcProof.target_matches :
    AbcInequalityRationals.Statement = (type_of% ArithmeticCore.rational_abc) :=
  rfl

theorem AbcProof.published_result : AbcInequalityRationals.Statement :=
  ArithmeticCore.rational_abc
