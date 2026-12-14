import Statements.UniformBombieriLang
import P.M99965

/-!
The public predicates for general type, domination and uniform point bounds agree
definitionally with their imported counterparts. The proof assembles the bounded-degree
vanishing polynomial, the bounded cover by irreducible subsets and the point-count
estimate into the three conjuncts of the statement.

Source · project-04 · Statements.UniformBombieriLangProved · lines 1–22
-/

namespace ReadingEdition.UniformBombieriLangAdapter

open w848704 renaming
  v556251 → importedClosed,
  w508020 → importedIrred
open w258468.v819083 renaming
  w805659 → importedLang,
  w096640 → importedUniformly,
  v419420 → importedUniform,
  v028199 → importedCount
open GT renaming
  v703907 → importedRegular,
  w909576 → importedGeneralType
open w803620.v893965 renaming
  v468098 → importedCutOutInWeight,
  w685947 → importedDominates,
  v566686 → importedPoints
open w395926 renaming
  v656763 → importedUniformVanishingPolynomial,
  v551462 → importedUniformLangCover,
  v655071 → importedUniformPointCount

-- Checking the underlying predicates ensures that both formulations impose the same
-- geometric and arithmetic conditions.
theorem UniformBombieriLangProof.pointBoundDefinitionsAgree :
    @UniformBombieriLang.DynamicalSetting.Closed = @importedClosed ∧
    @UniformBombieriLang.DynamicalSetting.Irred = @importedIrred ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Lang = @importedLang ∧
    @UniformBombieriLang.BirationalTypes.Regular = @importedRegular ∧
    @UniformBombieriLang.BirationalTypes.GeneralType = @importedGeneralType ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight = @importedCutOutInWeight ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.Dominates = @importedDominates ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.points = @importedPoints ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniformly = @importedUniformly ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniform = @importedUniform ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Count = @importedCount :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- The public conjunction is definitionally equal to the conjunction of the three
-- imported theorem types.
theorem UniformBombieriLangProof.uniformBombieriLangStatementEq : UniformBombieriLang.Statement = ((type_of% @importedUniformVanishingPolynomial) ∧ (type_of% @importedUniformLangCover) ∧ (type_of% @importedUniformPointCount)) :=
  rfl

theorem UniformBombieriLangProof.uniformBombieriLang : UniformBombieriLang.Statement :=
  -- Transporting the three proofs together establishes the public bounds in their
  -- required order.
  UniformBombieriLangProof.uniformBombieriLangStatementEq.mpr ⟨importedUniformVanishingPolynomial, importedUniformLangCover, importedUniformPointCount⟩

end ReadingEdition.UniformBombieriLangAdapter
