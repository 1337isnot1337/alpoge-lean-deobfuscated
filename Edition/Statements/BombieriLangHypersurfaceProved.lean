/- Reading edition
The proof converts projective varieties between the public and imported structures while
preserving their homogeneous prime ideals. These conversions transport the divisorial
hypersurface theorem, the two projective height results and the existence of bounded
presentation data, which together establish the public statement.
-/

import Statements.BombieriLangHypersurface
import P.Arithmetic.P.ProjectiveHeightAndVanishingBounds
import P.Vojta.G.GeneralTypeChartPresentation

namespace BombieriLangHypersurfaceProof

theorem definitions_eq :
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.ArithmeticCore.V.Vojta.Bounded2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.ArithmeticCore.V.Vojta.Exceptional2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.ArithmeticCore.V.Vojta.AlgOfSize2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.ArithmeticCore.V.Vojta.QuotOfSize2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.ArithmeticCore.V.SchemeSetting2.wedgeD2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.ArithmeticCore.V.SchemeSetting2.PluriForm2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.ArithmeticCore.V.SchemeSetting2.IsRegularOn2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.ArithmeticCore.V.SchemeSetting2.HasTrdeg2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.ArithmeticCore.V.SchemeSetting2.IsDivisorial2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.ArithmeticCore.V.SchemeSetting2.IndependentRatios2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.ArithmeticCore.V.SchemeSetting2.IsGeneralType2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.ArithmeticCore.V.SchemeSetting2.BigDivisorial2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def toImportedProjVariety2 {k : Type} [Field k] (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.ArithmeticCore.V.SchemeSetting2.ImportedProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def ofImportedProjVariety {k : Type} [Field k] (V : _root_.ArithmeticCore.V.SchemeSetting2.ImportedProjVariety k) : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, ofImportedProjVariety (toImportedProjVariety2 V) = V) ∧
      ∀ V : _root_.ArithmeticCore.V.SchemeSetting2.ImportedProjVariety k, toImportedProjVariety2 (ofImportedProjVariety V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem one_hypersurface_iff (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.DivisorialModels.OneHypersurface G ↔ _root_.ArithmeticCore.ProofSteps.importedOneHypersurface G :=
  ⟨fun h g k _ _ θ V => h g k θ (ofImportedProjVariety V), fun h g k _ _ θ V => h g k θ (toImportedProjVariety2 V)⟩

theorem generalCase_iff_imported (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver G ↔ _root_.ArithmeticCore.ProjectiveHeights2.importedGeneralOver G :=
  ⟨fun h g k _ _ θ V => h g k θ (ofImportedProjVariety V), fun h g k _ _ θ V => h g k θ (toImportedProjVariety2 V)⟩

theorem one_hypersurface_over_iff (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver G ↔ _root_.ArithmeticCore.ProjectiveHeights2.importedOneHypersurfaceOver G :=
  ⟨fun h g k _ _ θ V => h g k θ (ofImportedProjVariety V), fun h g k _ _ θ V => h g k θ (toImportedProjVariety2 V)⟩

theorem sizedDataExist_iff_imported : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist ↔ _root_.ArithmeticCore.V.SchemeSetting2.importedSizedDataExist :=
  ⟨fun h k _ _ V => h k (ofImportedProjVariety V), fun h k _ _ V => h k (toImportedProjVariety2 V)⟩

theorem iff : BombieriLangHypersurface.Statement ↔ ((type_of% @ArithmeticCore.ProofSteps.importedDivisorialHypersurfaceTheorem) ∧
    ((type_of% @ArithmeticCore.ProjectiveHeights2.importedGeneralHeightTheorem) ∧ (type_of% @ArithmeticCore.ProjectiveHeights2.importedProjectiveHypersurfaceTheorem)) ∧
      (type_of% @ArithmeticCore.V.SchemeSetting2.importedSizedDataExistenceTheorem)) :=
  and_congr (one_hypersurface_iff _) (and_congr (and_congr (generalCase_iff_imported _) (one_hypersurface_over_iff _)) sizedDataExist_iff_imported)

theorem published_result : BombieriLangHypersurface.Statement :=
  iff.2 ⟨ArithmeticCore.ProofSteps.importedDivisorialHypersurfaceTheorem, ⟨ArithmeticCore.ProjectiveHeights2.importedGeneralHeightTheorem,
    ArithmeticCore.ProjectiveHeights2.importedProjectiveHypersurfaceTheorem⟩, ArithmeticCore.V.SchemeSetting2.importedSizedDataExistenceTheorem⟩

end BombieriLangHypersurfaceProof
