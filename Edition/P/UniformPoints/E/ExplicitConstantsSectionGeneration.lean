/- Reading edition
Defines the explicit-constants statement that for m at least an Ackermann bound in n,
quotients of regular weight-m sections generate a general-type function field with dual
derivations.
-/

import P.AdditionalResults.G.GeneralTypeAndUniformPointBounds

set_option autoImplicit false
namespace UniformPoints2
open IntermediateField GT

def UniformGenerationBound : Prop := ∀ n : ℕ, ∀ m ≥ ack 9 (n + 1), ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  UniformBounds2.FinitenessOverClosure k K → GeneralType2 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → adjoin k {a | ∃ g g', Regular2 D m g ∧ Regular2 D m g' ∧ a = g / g'} = ⊤
end UniformPoints2
