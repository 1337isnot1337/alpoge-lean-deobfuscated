/- Reading edition
Defines constant and first-order coefficient formulas for cyclic quotient invariants at j
= 0 and 1728, together with reductions linking specialization, uniformization and
discriminants to torsion slopes.
-/

module
public import P.Consequences.S.SpecialJTorsionInvariantExpansion

@[expose] public section

namespace ArithmeticResults

open StatementData PowerSeries WeierstrassCurve
open scoped Classical

def SpecialJQuotientInvariants : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (specialJFamily j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → SpecialJPrimeNormData p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = specialJAutomorphismX j₀ θ (T₀.xRep 0) →
      ∃ θ' : K, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
          (cyclicQuotientCurve (specialJFamily j₀ (0 : K)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
          (cyclicQuotientCurve (specialJFamily j₀ (0 : K)) p T₀).c₆ = 0) ∨
        (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (cyclicQuotientCurve (specialJFamily j₀ (0 : K)) p T₀).c₄ = 0 ∧
          (cyclicQuotientCurve (specialJFamily j₀ (0 : K)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656)

def SpecialJQuotientLinearCoefficients : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (specialJLaurentCurve K j₀).toAffine.Point) (x₁ xL : K⟦X⟧), p.Prime → 5 ≤ p →
    SpecialJPrimeNormData p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K xL →
    constantCoeff xL = specialJAutomorphismX j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ C A : K⟦X⟧, (cyclicQuotientCurve (specialJLaurentCurve K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (cyclicQuotientCurve (specialJLaurentCurve K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        (j₀ = 1728 → (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∧
        (j₀ = 0 → (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296)

def SpecialJQuotientInvariantExpansion : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (specialJLaurentCurve K j₀).toAffine.Point) (x₁ xL : K⟦X⟧), p.Prime → 5 ≤ p →
    SpecialJPrimeNormData p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K xL →
    constantCoeff xL = specialJAutomorphismX j₀ θ (constantCoeff x₁) →
      ∃ (C A : K⟦X⟧) (θ' : K), (cyclicQuotientCurve (specialJLaurentCurve K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (cyclicQuotientCurve (specialJLaurentCurve K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        ((j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧ constantCoeff C = (a + b * θ') ^ 4 * 1296 ∧
            constantCoeff A = 0 ∧ (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∨
          (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ constantCoeff C = 0 ∧
            constantCoeff A = (a + b * θ') ^ 6 * 46656 ∧
            (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296))

def QuotientExpansionOfSpecialization : Prop :=
  SpecialJTorsionSpecialization → SpecialJQuotientInvariants → SpecialJQuotientLinearCoefficients → SpecialJQuotientInvariantExpansion

def TorsionSlopeOfQuotientExpansion : Prop :=
  TorsionQuotientDiscriminantIdentity → SpecialJQuotientInvariantExpansion → TorsionExpansionPrimeSlope

def QuotientInvariantsOfUniformization : Prop := ComplexUniformization3 → SpecialJQuotientInvariants

end ArithmeticResults
