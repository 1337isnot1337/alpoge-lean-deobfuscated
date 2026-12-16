/- Reading edition
The two presentations agree on how to evaluate a signed polynomial and take the common
zero set of a family at a parameter. Induction on chains gives the same hyperbolicity
condition on both sides, so the same partial recursive function computes the bound.
-/

import Statements.BombieriLangHeights
import P.AdditionalResults.S.SingleModuleImportPart3

namespace PolynomialModel

theorem definitions_eq :
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure = @_root_.ArithmeticCore.V.SchemeSetting2.SignedPolynomialCode ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure.val = @_root_.ArithmeticCore.V.SchemeSetting2.SignedPolynomialCode.val ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @_root_.ArithmeticCore.Hyperbolic2.ComplexVec ∧
    @BombieriLangHeights.Arithmetic.SearchHeights.zerosOf = @_root_.ArithmeticCore.SearchHeights2.commonZerosAtParameter :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem chainIff {N : ℕ} (S : Set (Fin N → ℂ)) (L : ℝ) (p q : Fin N → ℂ) :
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L p q ↔ _root_.ArithmeticCore.Hyperbolic2.ImportedChain S L p q := by
  constructor
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih

theorem hyperbolicModuloIff {N : ℕ} (S Δ : Set (Fin N → ℂ)) :
    BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ ↔ _root_.ArithmeticCore.Hyperbolic2.importedHyperbolicModulo S Δ :=
  ⟨fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (chainIff S L p q).2 hL.2⟩,
    fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (chainIff S L p q).1 hL.2⟩⟩

theorem iff : BombieriLangHeights.ExplicitlyComputed ↔ (type_of% @ArithmeticCore.SearchHeights2.importedHyperbolicAlgorithmTheorem) := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((hyperbolicModuloIff _ _).2 hm)⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((hyperbolicModuloIff _ _).1 hm)⟩

theorem published_result : BombieriLangHeights.ExplicitlyComputed :=
  iff.2 ArithmeticCore.SearchHeights2.importedHyperbolicAlgorithmTheorem

end PolynomialModel
