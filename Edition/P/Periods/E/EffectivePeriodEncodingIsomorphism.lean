/- Reading edition
Defines pairwise nonisomorphic period encoding lists, effective bounds for compatible
integral isomorphisms and a computable isomorphism test for bounded abelian varieties.
-/

import P.Periods.C.ComputablePeriodEncodingEnumeration
import P.Periods.E.EffectivePeriodAndPolarizationConditions

namespace PeriodLatticeRealization

open Matrix AbelianVarietyGalois NumberField IntermediateField

def IsIrredundantPeriodEnumeration (R : (AlgNumbers × AlgNumbers) × ℕ → List VarietyEncoding) (b : ℕ) : Prop := IsPeriodEncodingEnumeration R b ∧
  ∀ (α δ : AlgNumbers) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (R ((α, δ), b)).Pairwise fun x y => ∀ A B : AbelianVariety3 ℚ⟮α⟯, QuotientRepresentation x A → QuotientRepresentation y B → ¬ Isomorphic2 A B

def irredundantEnumerationStatement : Prop := ∀ [Primcodable AlgNumbers], fieldOpsComputable →
  (HeightFunctions.CenteredGaussianCombinations → ∀ b, ∃ R, Computable R ∧ IsIrredundantPeriodEnumeration R b) ∧
    (HeightFunctions.IsEffective → ∃ R, Computable R ∧ ∀ b, IsIrredundantPeriodEnumeration R b)

variable (β : ℕ → ℕ)

def EffectivePolarizedIsomorphismBound : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, HoldsForBoundedFields (β n) n fun {K A e g} F =>
  ∀ (B : AbelianVariety3 K) (F' : UniformizationData B e g) χ E E', IsCyclotomicCharacter χ → IsPolarizationForm F.complex E k.factorial →
    IsPolarizationForm F'.complex E' k.factorial → (∀ s, ScalesPolarization (F.law s) (χ s) E E) →
    (∀ s, ScalesPolarization (F'.law s) (χ s) E' E') → Isomorphic2 A B → ∃ a : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, IsUnit a ∧
      IntertwinesComplex F.complex F'.complex a ∧ (∀ s, IntertwinesGalois (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef

def ComputablePeriodIsomorphismTest [Primcodable AlgNumbers] : Prop := ∃ T : (AlgNumbers × ℕ) × VarietyEncoding × VarietyEncoding → Bool, Computable T ∧
  ∀ (α : AlgNumbers) (n : ℕ) [NumberField ℚ⟮α⟯] x y (A B : AbelianVariety3 ℚ⟮α⟯), 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n →
    (discr ℚ⟮α⟯).natAbs ≤ n → HasGoodReductionAbove (β n) n A → HasGoodReductionAbove (β n) n B → QuotientRepresentation x A → QuotientRepresentation y B →
      (T ((α, n), x, y) = true ↔ Isomorphic2 A B)

end PeriodLatticeRealization
