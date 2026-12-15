/- Reading edition
Defines dimension-bounded good reduction and formulates conditional computable enumeration
of projective encodings for abelian varieties with good reduction away from 2δ.
-/

import P.Periods.C.ComputableAbelianVarietyEnumeration

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField IntermediateField

def GoodReductionAwayFrom (b : ℕ) (δ : AlgNumbers) {K : ComplexSubfield} (A : AbelianVariety3 K) : Prop :=
  dim A ≤ b ∧ ∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), ‖E.e δ‖ = 1 → GoodReduction3 A w

def EnumeratesGoodReductionEncodings (R : (AlgNumbers × AlgNumbers) × ℕ → List VarietyEncoding) (b : ℕ) : Prop :=
  ∀ (α δ : AlgNumbers) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (∀ x ∈ R ((α, δ), b), ∃ A : AbelianVariety3 ℚ⟮α⟯, GoodReductionAwayFrom b (2 * δ) A ∧ QuotientRepresentation x A) ∧
      ∀ A : AbelianVariety3 ℚ⟮α⟯, GoodReductionAwayFrom b (2 * δ) A → ∃ x ∈ R ((α, δ), b), QuotientRepresentation x A

def goodReductionEnumerationStatement : Prop := ∀ [Primcodable AlgNumbers], fieldOpsComputable →
  (HeightFunctions.CenteredGaussianCombinations → ∀ b, ∃ R, Computable R ∧ EnumeratesGoodReductionEncodings R b) ∧
    (HeightFunctions.IsEffective → ∃ R, Computable R ∧ ∀ b, EnumeratesGoodReductionEncodings R b)

end PeriodLatticeRealization
