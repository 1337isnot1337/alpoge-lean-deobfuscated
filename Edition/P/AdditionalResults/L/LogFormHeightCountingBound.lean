/- Reading edition
Defines a height bound for specializations of logarithmic forms with algebraically
independent ratios, using a truncated counting function and a discriminant term.
-/

module
public import P.AdditionalResults.B.BoundedTruncationSpecializationFiniteness

@[expose] public section

namespace StatementData

open NumberField Height Module

def LogFormHeightCountingBound : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.IsLogForm2 m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ (U : P.SpecializationModel f) (c : ℝ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
        logHeight (fun i => φ ⟨P.x i, U.mapped_mem_singleton_field i⟩) / d ≤
          c * P.truncCount2 (fun i => φ ⟨P.x i, U.mapped_mem_singleton_field i⟩) + C * (1 + Real.log |(discr F : ℝ)|)

end StatementData
