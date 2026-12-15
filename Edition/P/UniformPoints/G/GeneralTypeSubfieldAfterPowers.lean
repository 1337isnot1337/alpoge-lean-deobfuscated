/- Reading edition
States that for sufficiently many independent copies of an extension, governed by an
Ackermann bound, the compositum contains a general type subfield over which everything is
algebraic.
-/

import P.AdditionalResults.G.GeneralTypeAndUniformPointBounds

set_option autoImplicit false
namespace UniformPoints2
open IntermediateField GT UniformBounds2 Set
def generalTypeSubfieldInPowers : Prop := PrimeDefects fun k Ω R _ _ _ _ _ _ => ∀ (s q d : ℕ) (t : Fin q → Ω) (y : Fin d → R) (θ : R) (P : MvPolynomial (Option (Fin q ⊕ Fin d)) k),
  let x : Option (Fin q ⊕ Fin d) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) y))
  FinitenessOverClosure k Ω → FinitenessOverClosure Ω R → GeneralType2 Ω R → IsTranscendenceBasis k t → IsTranscendenceBasis Ω y → adjoin k (range x) = ⊤ → P ≠ 0 → MvPolynomial.aeval x P = 0 →
    q + d + P.totalDegree ≤ s → ∀ n ≥ ack 8 (s + 1), ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (ι : Fin n → R →ₐ[Ω] L), IsIndependentCompositum ι →
      ∃ W : IntermediateField k L, GeneralType2 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
end UniformPoints2
