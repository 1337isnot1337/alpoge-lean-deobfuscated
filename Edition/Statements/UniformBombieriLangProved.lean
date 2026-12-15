/- Reading edition
The public predicates for general type, domination and uniform point bounds agree
definitionally with their imported counterparts. The proof assembles the bounded-degree
vanishing polynomial, the bounded cover by irreducible subsets and the point-count
estimate into the three conjuncts of the statement.
-/

import Statements.UniformBombieriLang
import P.AdditionalResults.U.UniformBombieriLangPointBounds

theorem UniformBombieriLangProof.definitions_eq :
    @UniformBombieriLang.DynamicalSetting.Closed = @_root_.Coordinates4.Closed2 ∧
    @UniformBombieriLang.DynamicalSetting.Irred = @_root_.Coordinates4.Irred2 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Lang = @_root_.UniformPoints2.PointBounds2.Lang2 ∧
    @UniformBombieriLang.BirationalTypes.Regular = @_root_.GT.Regular2 ∧
    @UniformBombieriLang.BirationalTypes.GeneralType = @_root_.GT.GeneralType2 ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight = @_root_.UniformBounds2.GeneralPosition2.CutOutInWeight2 ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.Dominates = @_root_.UniformBounds2.GeneralPosition2.Dominates2 ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.points = @_root_.UniformBounds2.GeneralPosition2.points2 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniformly = @_root_.UniformPoints2.PointBounds2.Uniformly2 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniform = @_root_.UniformPoints2.PointBounds2.Uniform3 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Count = @_root_.UniformPoints2.PointBounds2.Count2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem UniformBombieriLangProof.target_matches : UniformBombieriLang.Statement = ((type_of% @UniformPointResults.importedStrengthenedLargeImageExplicitBound) ∧ (type_of% @UniformPointResults.importedUniformLangCover) ∧ (type_of% @UniformPointResults.count2)) :=
  rfl

theorem UniformBombieriLangProof.published_result : UniformBombieriLang.Statement :=
  UniformBombieriLangProof.target_matches.mpr ⟨UniformPointResults.importedStrengthenedLargeImageExplicitBound, UniformPointResults.importedUniformLangCover, UniformPointResults.count2⟩
