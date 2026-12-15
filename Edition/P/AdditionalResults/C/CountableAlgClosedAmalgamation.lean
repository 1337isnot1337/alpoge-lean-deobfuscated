/- Reading edition
Constructs, for a countable field with embeddings into ℂ and an algebraically closed
field, an algebraically closed intermediate field compatible with both and covering a
given countable set.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.C.CountableFieldEmbeddingLemmas
import P.AdditionalResults.C.ComplexEmbeddingsAndFixedElements
import P.AdditionalResults.T.TranscendenceBasesAndFieldAutomorphisms

namespace Transcendence.K

open MvPolynomial
variable {A ι κ : Type} [CommRing A]

theorem exists_countable_algClosed_intermediate {F Ω : Type} [Field F] [Countable F] [Field Ω] [IsAlgClosed Ω]
    (i : F →+* ℂ) (e : F →+* Ω) {X : Set Ω} (hX : X.Countable) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (e' : F →+* L) (f : L →+* Ω) (g : L →+* ℂ),
      f.comp e' = e ∧ g.comp e' = i ∧ X ⊆ f.range := by
  exact exists_compatible_closed_extension i e hX

end Transcendence.K
