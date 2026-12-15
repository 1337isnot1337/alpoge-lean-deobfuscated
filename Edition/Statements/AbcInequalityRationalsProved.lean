/- Reading edition
The radical, exponent bound, tower and quantified inequality match the published definitions
by reduction. The final line uses the rational abc part of the joint proof with the log gap.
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
