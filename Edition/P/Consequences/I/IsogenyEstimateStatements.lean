/- Reading edition
Defines statements on lattice sums of inverse fourth powers, isogenous sublattice
decompositions, reduced quadratic form bounds, primitive representatives, Galois-invariant
sums with lower bounds, and a final height contradiction.
-/

module
public import P.Consequences.E.ExceptionalPrimeBoundReductionSteps

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate

open StatementData Real Module Matrix Complex
open scoped Classical

def SecondDerivSumFormula : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ), z ∉ Λ.lattice →
    HasSum (fun ω : Λ.lattice => 6 * ((z - ω) ^ 4)⁻¹) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2)

def SublatticeSumDecomp : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') →
      ∑' ω : Λ'.lattice, ((z - ω) ^ 4)⁻¹ =
        ∑ k ∈ Finset.range p, ∑' ω : Λ.lattice, ((z - k * t - ω) ^ 4)⁻¹

def SecondDerivSublatticeSum : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') → z ∉ Λ'.lattice →
      6 * Λ'.weierstrassP z ^ 2 - Λ'.g₂ / 2 =
        ∑ k ∈ Finset.range p, (6 * Λ.weierstrassP (z - k * t) ^ 2 - Λ.g₂ / 2)

def SublatticeSumFromComponents : Prop := SecondDerivSumFormula → SublatticeSumDecomp → SecondDerivSublatticeSum

def IsogenousLatticeExists : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) (originData ν₁ α β : ℤ), p.Prime → originData * β - ν₁ * α = 1 →
    ∃ Λ' : PeriodPair, Λ'.ω₁ = (originData * Λ.ω₁ + ν₁ * Λ.ω₂) / p ∧ Λ'.ω₂ = α * Λ.ω₁ + β * Λ.ω₂ ∧
      (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * Λ'.ω₁ ∈ Λ.lattice) ∧
      (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * Λ'.ω₁ ∈ Λ.lattice → k = k') ∧
      |(Λ'.ω₂ / Λ'.ω₁).im| * ‖(originData : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 = p * |(Λ.ω₂ / Λ.ω₁).im|

def ReducedQuadFormBound : Prop :=
  ∀ (Λ : PeriodPair) (l : ℝ) (M : ℕ) (originData ν₁ : ℤ), IsReducedPeriodPair Λ → 2 ≤ l → ‖Λ.ω₂ / Λ.ω₁‖ ≤ l →
    originData.natAbs ≤ M → ν₁.natAbs ≤ M → (originData ≠ 0 ∨ ν₁ ≠ 0) →
      1 ≤ ‖(originData : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ∧
      ‖(originData : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 ≤ 5 * l * M ^ 2 * |(Λ.ω₂ / Λ.ω₁).im|

def PrimitiveRepresentativeExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν : Fin 2 → ℤ), (fun i => (ν i : ZMod p)) ≠ 0 →
    ∃ originData ν₁ α β : ℤ, originData * β - ν₁ * α = 1 ∧
      max originData.natAbs ν₁.natAbs ≤ max (ν 0).natAbs (ν 1).natAbs ∧ ![(originData : ZMod p), ν₁] ≠ 0 ∧
      rowLineStabilizer ![(originData : ZMod p), ν₁] = rowLineStabilizer (fun i => (ν i : ZMod p))

def HalfTorsionSumReindex : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) [Fact p.Prime] (originData ν₁ α β : ℤ) (f : ℂ → ℂ),
    (∀ z, ∀ ω ∈ Λ.lattice, f (z + ω) = f z) →
      ∑ k ∈ Finset.range p, f ((α * Λ.ω₁ + β * Λ.ω₂) / 2 - k * ((originData * Λ.ω₁ + ν₁ * Λ.ω₂) / p)) =
        ∑ t : ZMod p, f (halfPeriodAddTorsionLift Λ ![(α : ZMod 2), β] (t • ![(originData : ZMod p), ν₁]))

def GaloisInvariantSumAlgebraic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicNumbers2) (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2), ν ≠ 0 → IsCompatibleTorsionData L j Λ (rowLineStabilizer ν) →
      ∃ γ : L, ((γ : AlgebraicNumbers2) : ℂ) =
        ∑ t : ZMod p, (6 * Λ.weierstrassP (halfPeriodAddTorsionLift Λ h (t • ν)) ^ 2 - Λ.g₂ / 2)

def InvariantSumLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicNumbers2) [NumberField L] (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2) (γ : L), 3 ≤ p → IsReducedPeriodPair Λ →
    IsCompatibleTorsionData L j Λ (rowLineStabilizer ν) →
    ((γ : AlgebraicNumbers2) : ℂ) =
      ∑ t : ZMod p, (6 * Λ.weierstrassP (halfPeriodAddTorsionLift Λ h (t • ν)) ^ 2 - Λ.g₂ / 2) → γ ≠ 0 →
      -(finrank ℚ L * Real.log (7 * p) + torsionHeightBound (finrank ℚ L) (ht j) p / 5) ≤
        Real.log ‖((γ : AlgebraicNumbers2) : ℂ)‖

def GammaLowerBound : Prop := PeriodAndPolynomialValueBounds → InvariantSumLowerBound

def NumberFieldHeightNonneg : Prop := ∀ (L : IntermediateField ℚ AlgebraicNumbers2) [NumberField L] (j : L), 0 ≤ ht j

def ScaleParameterBasics : Prop :=
  ∀ (p d : ℕ) (h : ℝ), p.Prime → 0 ≤ h → torsionHeightBound d h p ^ 30 < p → 3 ≤ p ∧ 2 ≤ torsionHeightBound d h p

def HeightBoundContradiction : Prop :=
  ∀ (p d M : ℕ) (h G W W' I N Y : ℝ), 0 ≤ h → torsionHeightBound d h p ^ 30 < p → M ^ 4 ≤ p → 0 < G → 0 < W →
    0 ≤ I → 1 ≤ N → Y * N = p * I → N ≤ 5 * torsionHeightBound d h p * (M : ℝ) ^ 2 * I →
    -(d * Real.log (7 * p) + torsionHeightBound d h p / 5) ≤ Real.log G → W⁻¹ ≤ Real.exp (torsionHeightBound d h p / 100) →
    W ≤ p * W' → (1 ≤ Y → G ≤ 10 ^ 4 / W' ^ 4 * Real.exp (-π * Y)) → False

end ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate
