import Statements.BombieriLangHypersurface
import P.Arithmetic.P.ProjectiveHeightAndVanishingBounds
import P.Vojta.G.GeneralTypeChartPresentation

/-!
The proof converts projective varieties between the public and imported structures while
preserving their homogeneous prime ideals. These conversions transport the divisorial
hypersurface theorem, the two projective height results and the existence of bounded
presentation data, which together establish the public statement.

Source · project-04 · Statements.BombieriLangHypersurfaceProved · lines 1–62
-/

namespace ReadingEdition.BombieriLangHypersurfaceAdapter

open ArithmeticCore.V.Vojta renaming
  Bounded2 → importedBounded,
  Exceptional2 → importedExceptional,
  AlgOfSize2 → importedAlgOfSize,
  QuotOfSize2 → importedQuotOfSize
open ArithmeticCore.V.SchemeSetting2 (ImportedProjVariety importedSizedDataExist)
open ArithmeticCore.V.SchemeSetting2 (importedSizedDataExistenceTheorem)
open ArithmeticCore.V.SchemeSetting2 renaming
  wedgeD2 → importedWedgeD,
  PluriForm2 → importedPluriForm,
  IsRegularOn2 → importedIsRegularOn,
  HasTrdeg2 → importedHasTrdeg,
  IsDivisorial2 → importedIsDivisorial,
  IndependentRatios2 → importedIndependentRatios,
  IsGeneralType2 → importedIsGeneralType,
  BigDivisorial2 → importedBigDivisorial
open ArithmeticCore.ProofSteps (importedOneHypersurface importedDivisorialHypersurfaceTheorem)
open ArithmeticCore.ProjectiveHeights2 (importedGeneralOver importedOneHypersurfaceOver)
open ArithmeticCore.ProjectiveHeights2 (importedGeneralHeightTheorem importedProjectiveHypersurfaceTheorem)

namespace BombieriLangHypersurfaceProof

-- The effective bounds and geometric predicates used in the four results agree by
-- definitional equality.
theorem vojtaDefinitions_eq_imported :
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @importedBounded ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @importedExceptional ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @importedAlgOfSize ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @importedQuotOfSize ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @importedWedgeD ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @importedPluriForm ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @importedIsRegularOn ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @importedHasTrdeg ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @importedIsDivisorial ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @importedIndependentRatios ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @importedIsGeneralType ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @importedBigDivisorial :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Copy the ambient dimension, defining ideal and its proofs into the imported
-- projective variety structure.
def toImportedProjVariety {k : Type} [Field k] (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : ImportedProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

-- The reverse conversion allows a public theorem to be applied to an imported variety.
def fromImportedProjVariety {k : Type} [Field k] (V : ImportedProjVariety k) : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

-- Both round trips recover the original variety because every structure field is
-- preserved.
theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, fromImportedProjVariety (toImportedProjVariety V) = V) ∧
      ∀ V : ImportedProjVariety k, toImportedProjVariety (fromImportedProjVariety V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

-- Converting the quantified variety in each direction transports the divisorial
-- hypersurface assertion for the same bound function.
theorem oneHypersurface_iff_imported (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.DivisorialModels.OneHypersurface G ↔ importedOneHypersurface G :=
  ⟨fun h g k _ _ θ V => h g k θ (fromImportedProjVariety V), fun h g k _ _ θ V => h g k θ (toImportedProjVariety V)⟩

-- The general height inequality transfers with the same coordinates and exceptional
-- set.
theorem generalOver_iff_imported (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver G ↔ importedGeneralOver G :=
  ⟨fun h g k _ _ θ V => h g k θ (fromImportedProjVariety V), fun h g k _ _ θ V => h g k θ (toImportedProjVariety V)⟩

-- Preserving the defining ideal keeps both the hypersurface nonmembership condition and
-- the point conditions unchanged.
theorem oneHypersurfaceOver_iff_imported (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver G ↔ importedOneHypersurfaceOver G :=
  ⟨fun h g k _ _ θ V => h g k θ (fromImportedProjVariety V), fun h g k _ _ θ V => h g k θ (toImportedProjVariety V)⟩

-- The variety conversions also preserve the function field used to express the
-- existence of sized data.
theorem sizedDataExist_iff_imported : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist ↔ importedSizedDataExist :=
  ⟨fun h k _ _ V => h k (fromImportedProjVariety V), fun h k _ _ V => h k (toImportedProjVariety V)⟩

-- Combine the four equivalences in the conjunction order of the public statement.
theorem iff : BombieriLangHypersurface.Statement ↔ ((type_of% @importedDivisorialHypersurfaceTheorem) ∧
    ((type_of% @importedGeneralHeightTheorem) ∧ (type_of% @importedProjectiveHypersurfaceTheorem)) ∧
      (type_of% @importedSizedDataExistenceTheorem)) :=
  and_congr (oneHypersurface_iff_imported _) (and_congr (and_congr (generalOver_iff_imported _) (oneHypersurfaceOver_iff_imported _)) sizedDataExist_iff_imported)

-- Apply the reverse implication to the four imported proofs with their prescribed
-- bounds.
theorem bombieriLangHypersurfaceTheorem : BombieriLangHypersurface.Statement :=
  iff.2 ⟨importedDivisorialHypersurfaceTheorem, ⟨importedGeneralHeightTheorem,
    importedProjectiveHypersurfaceTheorem⟩, importedSizedDataExistenceTheorem⟩

end BombieriLangHypersurfaceProof

end ReadingEdition.BombieriLangHypersurfaceAdapter
