/- Reading edition
Formulates finiteness of specializations into each number field with bounded truncated
count, assuming logarithmic forms with algebraically independent ratios.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

@[expose] public section

namespace StatementData

open NumberField

def BoundedTruncationFiniteness : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.IsLogForm2 m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.SpecializationModel f, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
      {φ : U.A →ₐ[ℚ] F | P.truncCount2 (fun i => φ ⟨P.x i, U.mapped_mem_singleton_field i⟩) ≤ B}.Finite

end StatementData
