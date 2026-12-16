import Statements.BombieriLangHeights
import P.AdditionalResults.S.SingleModuleImportPart3

/-!
The proof identifies the search procedures and their zero sets, then proves equivalence
of the two chain relations by induction. This transfers hyperbolicity modulo a subset
while preserving the partial recursive function that computes the height bound.

Source · project-09 · Statements.BombieriLangHeightsProvedD · lines 1–40
-/

namespace ReadingEdition.BombieriLangHeightsDAdapter

open ArithmeticCore.V.SchemeSetting2 renaming
  SignedPolynomialCode → ImportedSearchProcedure
open ArithmeticCore.V.SchemeSetting2.SignedPolynomialCode renaming
  val → importedSearchProcedureValue
open ArithmeticCore.Hyperbolic2 (ImportedChain importedHyperbolicModulo)
open ArithmeticCore.Hyperbolic2 renaming
  ComplexVec → ImportedHyperbolicSpace
open ArithmeticCore.SearchHeights2 (importedHyperbolicAlgorithmTheorem)
open ArithmeticCore.SearchHeights2 renaming
  commonZerosAtParameter → importedSearchZerosOf

namespace ExplicitHeightAlgorithmProof

-- Definitional equality ensures that both algorithms interpret the same input
-- procedures and zero sets.
theorem searchDefinitionsAgree :
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure = @ImportedSearchProcedure ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure.val = @importedSearchProcedureValue ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @ImportedHyperbolicSpace ∧
    @BombieriLangHeights.Arithmetic.SearchHeights.zerosOf = @importedSearchZerosOf :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Induction transports chains in both directions without changing their length or
-- endpoints.
theorem chainIff {N : ℕ} (S : Set (Fin N → ℂ)) (L : ℝ) (p q : Fin N → ℂ) :
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L p q ↔ ImportedChain S L p q := by
  constructor
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih

-- Preserving the length of each chain transfers the arbitrarily short chain condition
-- used in hyperbolicity.
theorem hyperbolicModuloIff {N : ℕ} (S Δ : Set (Fin N → ℂ)) :
    BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ ↔ importedHyperbolicModulo S Δ :=
  ⟨fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (chainIff S L p q).2 hL.2⟩,
    fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (chainIff S L p q).1 hL.2⟩⟩

-- The same partial recursive function works in both formulations once the hyperbolicity
-- hypothesis is translated.
theorem iff : BombieriLangHeights.ExplicitlyComputed ↔ (type_of% @importedHyperbolicAlgorithmTheorem) := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((hyperbolicModuloIff _ _).2 hm)⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((hyperbolicModuloIff _ _).1 hm)⟩

-- The reverse implication transfers the imported existence proof to ExplicitlyComputed.
theorem proveExplicitHeightAlgorithm : BombieriLangHeights.ExplicitlyComputed :=
  iff.2 importedHyperbolicAlgorithmTheorem

end ExplicitHeightAlgorithmProof

end ReadingEdition.BombieriLangHeightsDAdapter
