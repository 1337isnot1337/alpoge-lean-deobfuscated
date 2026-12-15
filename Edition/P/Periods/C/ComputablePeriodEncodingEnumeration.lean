/- Reading edition
Defines soundness and completeness of period encoding lists for abelian varieties
satisfying good reduction conditions and formulates conditional computability of such
enumerations.
-/

import P.Periods.E.EffectiveGoodReductionEnumeration

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField IntermediateField

def IsPeriodEncodingEnumeration (R : (AlgNumbers × AlgNumbers) × ℕ → List VarietyEncoding) (b : ℕ) : Prop :=
  ∀ (α δ : AlgNumbers) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (∀ x ∈ R ((α, δ), b), ∃ A : AbelianVariety3 ℚ⟮α⟯, GoodReductionAwayFrom b δ A ∧ QuotientRepresentation x A) ∧
      ∀ A : AbelianVariety3 ℚ⟮α⟯, GoodReductionAwayFrom b δ A → ∃ x ∈ R ((α, δ), b), QuotientRepresentation x A

def enumerationAwayStatement : Prop := (∃ _ : Primcodable AlgNumbers, fieldOpsComputable) ∧ ∀ [Primcodable AlgNumbers], fieldOpsComputable →
  (HeightFunctions.CenteredGaussianCombinations → ∀ b, ∃ R, Computable R ∧ IsPeriodEncodingEnumeration R b) ∧
    (HeightFunctions.IsEffective → ∃ R, Computable R ∧ ∀ b, IsPeriodEncodingEnumeration R b)

end PeriodLatticeRealization
