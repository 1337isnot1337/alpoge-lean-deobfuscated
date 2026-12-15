/- Reading edition
Defines explicit bounds on general type intermediate fields and algebra embeddings using
either polynomial presentation data or eventual growth of regular section dimensions.
-/

import P.AdditionalResults.U.UniformGeneralTypePointBounds

set_option autoImplicit false
namespace UniformPoints2.CertificateWiring
open MvPolynomial IntermediateField GT
def GeneralTypeFieldAndEmbeddingBounds (B : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := {W : IntermediateField k L | GeneralType2 k W}.encard ≤ B ∧
  ∀ (W : Type) [Field W] [Algebra k W], GeneralType2 k W → ENat.card (W →ₐ[k] L) ≤ B
def GeneralTypeBoundsOfAffinePresentation : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (N δ : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L), UniformBounds2.GeneralPosition2.CutOutInWeight2 δ X →
  (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → GeneralTypeFieldAndEmbeddingBounds (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24)) k L
def FieldCountFromSectionGrowth : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (n v : ℕ) (z : Fin n → L) (D : Fin n → Derivation k L L), GeneralType2 k L →
  IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → (∀ᶠ j : ℕ in Filter.atTop, Module.finrank k (Submodule.span k {g | Regular2 D j g}) ≤ v * j ^ n) →
    GeneralTypeFieldAndEmbeddingBounds (2 ^ (v + 2) ^ 2 ^ (4 * n + 44)) k L
end UniformPoints2.CertificateWiring
