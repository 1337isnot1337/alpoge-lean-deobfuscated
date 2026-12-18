import Statements.BombieriLangHeights
import P.Arithmetic.A.AssembledExplicitInequalitiesPart2

/-!
The argument converts the pairs underlying the divisorial height inequality while
preserving their field, coordinates, derivations and boundary equations. It combines the
imported quantitative Lang–Vojta inequality with the implication from logarithmic forms
to divisorial forms.

Source · project-05 · Statements.BombieriLangHeightsProvedC · lines 1–37
-/

namespace ReadingEdition.BombieriLangHeightsCAdapter

open ArithmeticCore.V.Vojta renaming
  Bounded2 → importedBounded,
  Exceptional2 → importedExceptional,
  AlgOfSize2 → importedAlgOfSize,
  QuotOfSize2 → importedQuotOfSize,
  Specialises2 → importedSpecialises
open ArithmeticCore.V.SchemeSetting2 renaming
  IsDivisorial2 → importedIsDivisorial
open StatementData renaming
  Pair → ImportedPair
open StatementData.Pair renaming
  mk → makeImportedPair
open ArithmeticCore.ProofSteps (ImportedLangVojtaWith importedLogFormsAreDivisorialProof)
open ArithmeticCore.ProofSteps (importedQuantitativeLangVojtaProof)

namespace BombieriLangFormsTransfer

-- Definitional equality identifies the effective size, specialization and divisorial
-- predicates.
theorem effectiveAndDivisorialDefinitionsAgree :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @importedBounded ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @importedExceptional ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @importedAlgOfSize ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @importedQuotOfSize ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @importedSpecialises ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @importedIsDivisorial :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Passing every field explicitly preserves the dependent data of the pair under
-- conversion.
def toPair (P : BombieriLangHeights.AbcStatement.Pair) : ImportedPair :=
  @makeImportedPair P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.adjoin_x P.n P.der P.r P.g P.deg P.homogeneous P.proper

def ofPair (P : ImportedPair) : BombieriLangHeights.AbcStatement.Pair :=
  @BombieriLangHeights.AbcStatement.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.coordinatesGenerateField P.n P.basisOfQDerivations P.r P.g P.deg P.homogeneous P.proper

-- Both round trips reduce to the original pair by definitional equality.
theorem inverse : (∀ P, ofPair (toPair P) = P) ∧ ∀ P, toPair (ofPair P) = P :=
  ⟨fun _ => rfl, fun _ => rfl⟩

-- Converting the quantified pair transfers the Lang–Vojta inequality for any bound
-- function.
theorem langVojtaWithIffImported (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.DivisorialModels.LangVojtaWith G ↔ ImportedLangVojtaWith G :=
  ⟨fun h g P => h g (ofPair P), fun h g P => h g (toPair P)⟩

-- The two directions align the explicit public parameters with the implicit parameters
-- of the imported theorem.
theorem logFormsAreDivisorialIffImported : BombieriLangHeights.LogFormsAreDivisorial ↔ (type_of% @importedLogFormsAreDivisorialProof) :=
  ⟨fun h {P m k f} => h (ofPair P) m k f, fun h P m k f => @h (toPair P) m k f⟩

-- Combining the equivalences specializes the inequality to the required Ackermann bound
-- and retains the logarithmic form implication.
theorem iff : BombieriLangHeights.WithForms ↔ ((type_of% @importedQuantitativeLangVojtaProof) ∧
    (type_of% @importedLogFormsAreDivisorialProof)) :=
  and_congr (langVojtaWithIffImported _) logFormsAreDivisorialIffImported

-- The imported inequality and divisorial form theorem together establish WithForms.
theorem bombieriLangWithFormsProved : BombieriLangHeights.WithForms :=
  iff.2 ⟨importedQuantitativeLangVojtaProof, @importedLogFormsAreDivisorialProof⟩

end BombieriLangFormsTransfer

end ReadingEdition.BombieriLangHeightsCAdapter
