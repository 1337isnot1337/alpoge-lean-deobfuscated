import Statements.UniformBombieriLang
import P.AdditionalResults.U.UniformBombieriLangPointBounds

/-!
The public predicates for general type, domination and uniform point bounds agree
definitionally with their imported counterparts. The proof assembles the bounded-degree
vanishing polynomial, the bounded cover by irreducible subsets and the point-count
estimate into the three conjuncts of the statement.

Source · project-04 · Statements.UniformBombieriLangProved · lines 1–22
-/

namespace ReadingEdition.UniformBombieriLangAdapter

open Coordinates4 renaming
  Closed2 → importedClosed,
  Irred2 → importedIrred
open UniformPoints2.PointBounds2 renaming
  Lang2 → importedLang,
  Uniformly2 → importedUniformly,
  Uniform3 → importedUniform,
  Count2 → importedCount
open GT renaming
  Regular2 → importedRegular,
  GeneralType2 → importedGeneralType
open UniformBounds2.GeneralPosition2 renaming
  CutOutInWeight2 → importedCutOutInWeight,
  Dominates2 → importedDominates,
  points2 → importedPoints
open UniformPointResults (importedUniformLangCover)
open UniformPointResults renaming
  importedStrengthenedLargeImageExplicitBound → importedUniformVanishingPolynomial,
  count2 → importedUniformPointCount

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
