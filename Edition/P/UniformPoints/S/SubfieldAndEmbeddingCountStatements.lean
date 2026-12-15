/- Reading edition
Defines uniform computable bounds on the number of regular intermediate subfields of a
presented extension and on the number of embeddings of any regular field into it.
-/

import P.UniformPoints.Q.QuantitativeUniformityStatements

set_option autoImplicit false
namespace UniformPoints2
open MvPolynomial IntermediateField

def ForAllPresentedExtensions (p : ℕ → ℕ → ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (σ N : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L),
    N ≤ σ → UniformBounds2.GeneralPosition2.CutOutInWeight2 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → p σ (G σ) k L
def RegularSubfieldCount : Prop := ForAllPresentedExtensions fun σ B k L _ _ _ => {W : IntermediateField k L | recursiveStep σ k W}.encard ≤ B
def FiniteGeneralTypeEmbeddings : Prop := ForAllPresentedExtensions fun σ B k L _ _ _ => ∀ (W : Type) [Field W] [Algebra k W], recursiveStep σ k W → ENat.card (W →ₐ[k] L) ≤ B
end UniformPoints2
