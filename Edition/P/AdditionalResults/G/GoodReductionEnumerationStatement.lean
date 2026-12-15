/- Reading edition
Defines when a computable list enumerates, up to the encoding relation, all abelian
varieties of bounded dimension with good reduction away from 2δ over fields ℚ(α) of
bounded degree.
-/

import P.AdditionalResults.A.AbelianVarietyFinitenessStatements

namespace PeriodLatticeMain

open NumberField IntermediateField Module

def AbelianVariety2.GoodReductionAwayFrom {K : Ground2} (A : AbelianVariety2 K) (b : ℕ) (δ : 𝓞 K) : Prop :=
  A.dim2 ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.GoodReduction3 w

def isGoodReductionEnumeration (L : (Algebraic2 × Algebraic2) × ℕ → List (List Algebraic2 × List (List (Algebraic2 × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : AbelianVariety2 ℚ⟮α⟯, A.GoodReductionAwayFrom b (2 * δ) ∧ QuotientRepresentation x A) ∧
      ∀ A : AbelianVariety2 ℚ⟮α⟯, A.GoodReductionAwayFrom b (2 * δ) → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), QuotientRepresentation x A

def goodReductionEnumerationStatement : Prop := ∀ [Primcodable Algebraic2], fieldOpsComputable →
  (HeightFunctions.CenteredGaussianCombinations → ∀ b, ∃ L, Computable L ∧ isGoodReductionEnumeration L b) ∧
    (HeightFunctions.IsEffective → ∃ L, Computable L ∧ ∀ b, isGoodReductionEnumeration L b)

end PeriodLatticeMain
