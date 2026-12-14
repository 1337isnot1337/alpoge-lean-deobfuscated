import Statements.BombieriLangConjecture
import P.M15044

/-!
The argument identifies the effective and geometric predicates and converts projective
varieties by preserving their homogeneous prime ideals. This transfers both the ordinary
Bombieri–Lang assertion and its quantitative version with the prescribed Ackermann
bound.

Source · project-05 · Statements.BombieriLangConjectureProvedA · lines 1–53
-/

namespace ReadingEdition.BombieriLangConjectureAAdapter

open w439130.V.w618655 renaming
  v992012 → importedBounded,
  w536890 → importedExceptional,
  w854558 → importedAlgOfSize,
  w913216 → importedQuotOfSize
open w439130.V.w052580 renaming
  w172914 → importedWedgeD,
  w187923 → ImportedPluriForm,
  w818004 → importedIsRegularOn,
  w502629 → importedHasTrdeg,
  w556954 → importedIsDivisorial,
  w816067 → importedIndependentRatios,
  w776944 → importedIsGeneralType,
  w736076 → importedBigDivisorial,
  w475708 → ImportedProjVariety,
  w610358 → ImportedBombieriLang,
  w513902 → ImportedBombieriLangWith
open w439130.w534333 renaming
  w602599 → importedBombieriLangProof,
  w805179 → importedQuantitativeBombieriLangProof

namespace BombieriLangBoundTransfer

-- The size conditions and differential form predicates agree definitionally across the
-- two formulations.
theorem effectiveAndGeometricDefinitionsAgree :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @importedBounded ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @importedExceptional ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @importedAlgOfSize ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @importedQuotOfSize ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @importedWedgeD ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @ImportedPluriForm ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @importedIsRegularOn ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @importedHasTrdeg ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @importedIsDivisorial ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @importedIndependentRatios ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @importedIsGeneralType ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @importedBigDivisorial :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- The conversion preserves the ambient dimension, defining ideal and proofs that it
-- defines a projective variety.
def toImportedProjVariety {k : Type} [Field k] (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : ImportedProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def ofImportedProjVariety {k : Type} [Field k] (V : ImportedProjVariety k) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

-- The inverse identities ensure that converting a projective variety in either
-- direction loses no data.
theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, ofImportedProjVariety (toImportedProjVariety V) = V) ∧
      ∀ V : ImportedProjVariety k, toImportedProjVariety (ofImportedProjVariety V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

-- Converting the quantified variety suffices to transfer the ordinary Bombieri–Lang
-- assertion.
theorem bombieriLangIffImported : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ↔ ImportedBombieriLang :=
  ⟨fun h k _ _ V => h k (ofImportedProjVariety V), fun h k _ _ V => h k (toImportedProjVariety V)⟩

-- Keeping the bound function arbitrary establishes the quantitative equivalence before
-- specialization.
theorem bombieriLangWithIffImported (G : ℕ → ℕ) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G ↔ ImportedBombieriLangWith G :=
  ⟨fun h g k _ _ θ V => h g k θ (ofImportedProjVariety V), fun h g k _ _ θ V => h g k θ (toImportedProjVariety V)⟩

-- The conjunction specializes the quantitative equivalence to the prescribed Ackermann
-- function.
theorem iff : BombieriLangConjecture.BombieriLangBound ↔
    ((type_of% @importedBombieriLangProof) ∧ (type_of% @importedQuantitativeBombieriLangProof)) :=
  and_congr bombieriLangIffImported (bombieriLangWithIffImported _)

-- The two imported proofs establish precisely the Bombieri–Lang bound component of the
-- public statement.
theorem bombieriLangBoundProved : BombieriLangConjecture.BombieriLangBound :=
  iff.2 ⟨importedBombieriLangProof, importedQuantitativeBombieriLangProof⟩

end BombieriLangBoundTransfer

end ReadingEdition.BombieriLangConjectureAAdapter
