import Statements.BombieriLangConjecture
import P.Hyperbolicity.H.HyperbolicProofInputAssembly

/-!
The proof transfers the generated Lang–Vojta finiteness result between two equivalent
representations of a model by preserving its coordinates and generation property. It
then combines this result with finiteness of rational points on the stated hyperbolic
projective loci.

Source · project-01 · Statements.BombieriLangConjectureProvedB · lines 1–48
-/

namespace ReadingEdition.BombieriLangConjectureBAdapter

open ArithmeticCore.V.SchemeSetting2 (ImportedModel)
open ArithmeticCore.V.SchemeSetting2 renaming
  wedgeD2 → importedWedgeD,
  PluriForm2 → importedPluriForm,
  HasTrdeg2 → importedHasTrdeg,
  IndependentRatios2 → importedIndependentRatios
open ArithmeticCore.Hyperbolic2.Log2 (importedLangVojtaGenerated generatedLangVojtaFinitenessProof)
open ArithmeticCore.Hyperbolic2.Log2 renaming
  OffBoundary2 → importedOffBoundary,
  IsLogOn2 → importedIsLogOn,
  IsLogGeneralType2 → importedIsLogGeneralType
open ArithmeticCore.Hyperbolic2 (hyperbolicFinitenessProof)
open ArithmeticCore.Hyperbolic2 renaming
  HyperbolicFinite2 → importedHyperbolicFinite

namespace LangVojtaFinitenessProof

-- Compare differential forms, transcendence, independence of ratios, logarithmic
-- conditions and the hyperbolic finiteness predicate by definitional equality.
theorem logarithmicAndHyperbolicDefinitionsAgree :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @importedWedgeD ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @importedPluriForm ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @importedHasTrdeg ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @importedIndependentRatios ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.OffBoundary = @importedOffBoundary ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogOn = @importedIsLogOn ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @importedIsLogGeneralType ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.HyperbolicFinite = @importedHyperbolicFinite :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Repackage the public model with the same coordinates and coordinate generation proof.
def toImportedModel {k K : Type} [Field k] [Field K] [Algebra k K] (Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K) :
    ImportedModel k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  coordinatesGenerateField := Y.adjoin_x

-- Recover a public model by copying each structure field back. The generation
-- proof called `coordinatesGenerateField` supplies `adjoin_x`.
def toPublicModel {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  adjoin_x := Y.coordinatesGenerateField

-- Both conversions preserve every field, so their composites are identities by
-- reflexivity.
theorem inverse {k K : Type} [Field k] [Field K] [Algebra k K] :
    (∀ Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K, toPublicModel (toImportedModel Y) = Y) ∧
      ∀ Y : ImportedModel k K, toImportedModel (toPublicModel Y) = Y :=
  ⟨fun _ => rfl, fun _ => rfl⟩

-- Transport each universally quantified finiteness assertion by converting its model
-- argument.
theorem generatedFinitenessIffImported : BombieriLangConjecture.Arithmetic.Hyperbolic.Log.LangVojtaGenerated ↔ importedLangVojtaGenerated :=
  ⟨fun h k K _ _ _ _ Y => h k K (toPublicModel Y), fun h k K _ _ _ _ Y => h k K (toImportedModel Y)⟩

-- Only the generated Lang–Vojta conjunct requires a change of model representation.
theorem iff : BombieriLangConjecture.LangVojtaFiniteness ↔
    ((type_of% @generatedLangVojtaFinitenessProof) ∧ (type_of% @hyperbolicFinitenessProof)) :=
  and_congr generatedFinitenessIffImported Iff.rfl

-- Apply the reverse equivalence to the two imported finiteness proofs.
theorem proveLangVojtaFiniteness : BombieriLangConjecture.LangVojtaFiniteness :=
  iff.2 ⟨generatedLangVojtaFinitenessProof, hyperbolicFinitenessProof⟩

end LangVojtaFinitenessProof

end ReadingEdition.BombieriLangConjectureBAdapter
