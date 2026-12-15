/- Reading edition
Defines when a list function enumerates every abelian variety of bounded dimension with
good reduction away from δ over ℚ(α), and the corresponding computable enumeration
statement.
-/

import P.AdditionalResults.G.GoodReductionEnumerationStatement

namespace PeriodLatticeMain

open NumberField IntermediateField Module

def isEnumerationAwayFrom (L : (Algebraic2 × Algebraic2) × ℕ → List (List Algebraic2 × List (List (Algebraic2 × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : AbelianVariety2 ℚ⟮α⟯, A.GoodReductionAwayFrom b δ ∧ QuotientRepresentation x A) ∧
      ∀ A : AbelianVariety2 ℚ⟮α⟯, A.GoodReductionAwayFrom b δ → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), QuotientRepresentation x A

def enumerationAwayStatement : Prop := (∃ _ : Primcodable Algebraic2, fieldOpsComputable) ∧ ∀ [Primcodable Algebraic2],
  fieldOpsComputable → (HeightFunctions.CenteredGaussianCombinations → ∀ b, ∃ L, Computable L ∧ isEnumerationAwayFrom L b) ∧
    (HeightFunctions.IsEffective → ∃ L, Computable L ∧ ∀ b, isEnumerationAwayFrom L b)

end PeriodLatticeMain
