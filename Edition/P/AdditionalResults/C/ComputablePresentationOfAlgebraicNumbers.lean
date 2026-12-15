/- Reading edition
Asserts the existence of an encoding of the algebraic closure of ℚ with computable field
operations, effective kernel data, and a complex embedding satisfying the required
computability tests.
-/

import P.AdditionalResults.P.PadicFormulaDecidability
import P.AdditionalResults.C.ComputableAlgebraicNumberPresentation
import P.AdditionalResults.E.EffectivePadicEmbeddingSelection
import P.AdditionalResults.C.ComputableComplexEmbeddingComparisons
import P.AdditionalResults.U.UniformBoundsForDefinableFamilies

namespace Computable2

theorem exists_computable_presentation_algebraic_numbers : ∃ (_ : Primcodable AlgNumbers) (_ : tailComplementSum.ComputableArith) (e : PadicEmbeddings) (ε : AlgNumbers →+* ℂ),
    Vojta e ∧ KernelTestBounds ε := by
  obtain ⟨_, h⟩ := exists_computable_algebraic_numbers padic_sentences_decidable
  obtain ⟨e, he⟩ := exists_effective_form padic_sentences_decidable listConjugacy_decidable
  obtain ⟨ε, hε⟩ := exists_computable_embedding
  exact ⟨_, h, e, ε, ⟨h.add, h.mul, listConjugacy_decidable, he⟩, hε⟩

end Computable2
