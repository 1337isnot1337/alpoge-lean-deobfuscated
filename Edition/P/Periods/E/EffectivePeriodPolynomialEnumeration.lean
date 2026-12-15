/- Reading edition
Defines aggregate height bounds and a conditional computable enumeration of period
polynomial encodings for abelian varieties over simple number field extensions.
-/

import P.Periods.C.ComputableAbelianVarietyEnumeration
import P.Periods.E.EffectiveEightfoldPeriodLatticeTransfer
import P.Periods.C.ComputableDivisibleThetaLevels

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField IntermediateField Finset

def aggregateLevelHeightBound (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := FieldOfDefinitionBounds.torsionFieldDegreeBound (levelThirtyTwoDegreeBound b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1), C g d)

def uniformLevelHeightBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  aggregateLevelHeightBound (finalBound5 e) fun g => parameterizedHeightSumBound e C g (finalBound5 e g)

def EffectivePeriodPolynomialEnumeration : Prop := ∀ [Primcodable AlgNumbers], fieldOpsComputable →
  ∃ R : (ℕ × ℕ) × AlgNumbers × ℕ → List VarietyEncoding, Computable R ∧ ∀ (b E : ℕ) (α : AlgNumbers) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n →
    (∀ x ∈ R ((b, E), α, n), ∃ A : AbelianVariety3 ℚ⟮α⟯, HasGoodReductionAbove b n A ∧ QuotientRepresentation x A) ∧
      ∀ e C, HeightFunctions.EliminationBound e C → uniformLevelHeightBound e C b ≤ E → Module.finrank ℚ ℚ⟮α⟯ ≤ min b n →
        (discr ℚ⟮α⟯).natAbs ≤ n → ∀ A : AbelianVariety3 ℚ⟮α⟯, HasGoodReductionAbove b n A → ∃ x ∈ R ((b, E), α, n), QuotientRepresentation x A

end PeriodLatticeRealization
