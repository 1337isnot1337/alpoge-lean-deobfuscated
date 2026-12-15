/- Reading edition
States that bounded-weight ratios generate Galois-stable subfields and that general type
fields with controlled derivation growth have finitely many automorphisms, linearly
bounded in the growth rate.
-/

import P.AdditionalResults.G.GeneralTypeAndUniformPointBounds

set_option autoImplicit false
namespace UniformPoints2
open IntermediateField GT

def RegularQuotientsGenerate : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ n : ℕ, ∀ m ≥ G n, ∀ (k N : Type) [Field k] [CharZero k] [Field N] [Algebra k N] (K : IntermediateField k N) [IsGalois K N]
  (z : Fin n → N) (D : Fin n → Derivation k N N), UniformBounds2.FinitenessOverClosure k N → GeneralType2 k N → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → (∀ i, z i ∈ K) →
    adjoin k {a | ∃ g ∈ K, ∃ g' ∈ K, Regular2 D m g ∧ Regular2 D m g' ∧ a = g / g'} = K
def automorphismCountBound : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n : ℕ) (v : ℝ) (k N : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field N] [Algebra k N]
  (z : Fin n → N) (D : Fin n → Derivation k N N), GeneralType2 k N → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
    (∀ᶠ j : ℕ in Filter.atTop, (Module.finrank k (Submodule.span k {g | Regular2 D j g}) : ℝ) ≤ v * j ^ n) → Finite (N ≃ₐ[k] N) ∧ (Nat.card (N ≃ₐ[k] N) : ℝ) ≤ G n * v
end UniformPoints2
