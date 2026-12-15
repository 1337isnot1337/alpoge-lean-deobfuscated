/- Reading edition
Formulates reductions from torsion specialization, rescaling symmetry, and a discriminant
identity to adapted power series expansions of the torsion invariant near special
j-values.
-/

module
public import P.Consequences.S.SpecialJInvariantTorsionLifts
public import P.Consequences.C.CyclicQuotientTorsionHeightInputs

@[expose] public section

namespace ArithmeticResults

open StatementData PowerSeries WeierstrassCurve
open scoped Classical

noncomputable abbrev specialJLaurentCurve (K : Type) [Field K] (j₀ : ℤ) :
    WeierstrassCurve (LaurentSeries K) :=
  specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)

def isTorsionInvariantExpansion {K : Type} [Field K] (p : ℕ) (j₀ : ℤ)
    (T : (specialJLaurentCurve K j₀).toAffine.Point) (φ : K⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ ∀ μ : ℕ, ∃ g : K⟦X⟧,
    torsionInvariant (specialJLaurentCurve K j₀) p T - j₀ -
        Polynomial.aeval (jInv2 (specialJLaurentCurve K j₀) - j₀) (trunc μ φ) =
      (jInv2 (specialJLaurentCurve K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g

def TorsionQuotientDiscriminantIdentity : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      (cyclicQuotientCurve W p T).Δ * (∏ k ∈ Finset.Ico 1 p, importedTwoCubic W ((k • T).xRep 0)) ^ 2 =
        W.Δ ^ p

def SpecialJTorsionSpecialization : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (specialJLaurentCurve K j₀).toAffine.Point) (x₁ : K⟦X⟧), p.Prime → 5 ≤ p →
    addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
      ∃ T₀ : (specialJFamily j₀ (0 : K)).toAffine.Point, addOrderOf T₀ = p ∧
        ∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧,
          (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x ∧ constantCoeff x = (k • T₀).xRep 0

def SpecialFiberTorsionInvariantValue : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (specialJFamily j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → SpecialJPrimeNormData p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = specialJAutomorphismX j₀ θ (T₀.xRep 0) →
      torsionInvariant (specialJFamily j₀ (0 : K)) p T₀ = j₀

def SpecialValueOfDiscriminantIdentity : Prop := TorsionQuotientDiscriminantIdentity → SpecialFiberTorsionInvariantValue

def TorsionInvariantRescaleSymmetry : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (specialJLaurentCurve K j₀).toAffine.Point) (x₁ xL : K⟦X⟧), p.Prime → 5 ≤ p →
    SpecialJPrimeNormData p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K xL →
    constantCoeff xL = specialJAutomorphismX j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ J : K⟦X⟧, torsionInvariant (specialJLaurentCurve K j₀) p T = HahnSeries.ofPowerSeries ℤ K J ∧
        rescale (if j₀ = 1728 then -1 else θ) J = J

def RescaleSymmetryOfVariableChange : Prop :=
  TorsionInvariantVariableChange → OddDivisionPolynomialCriterion → TorsionInvariantRescaleSymmetry

def TorsionInvariantExpansionExists : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (specialJLaurentCurve K j₀).toAffine.Point) (x₁ xL : K⟦X⟧), p.Prime → 5 ≤ p →
    SpecialJPrimeNormData p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K xL →
    constantCoeff xL = specialJAutomorphismX j₀ θ (constantCoeff x₁) →
      ∃ φ : K⟦X⟧, isTorsionInvariantExpansion p j₀ T φ

def ExpansionOfSpecializationAndSymmetry : Prop :=
  SpecialJTorsionSpecialization → TorsionInvariantRescaleSymmetry → SpecialFiberTorsionInvariantValue → TorsionInvariantExpansionExists

def TorsionExpansionPrimeSlope : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (specialJLaurentCurve K j₀).toAffine.Point) (x₁ xL : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    SpecialJPrimeNormData p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K xL →
    constantCoeff xL = specialJAutomorphismX j₀ θ (constantCoeff x₁) → isTorsionInvariantExpansion p j₀ T φ →
      isSpecialJPrimeSlope p j₀ (coeff 1 φ)

def TorsionExpansionIsAdaptedLift : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (specialJLaurentCurve K j₀).toAffine.Point) (x₁ xL : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    SpecialJPrimeNormData p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K xL →
    constantCoeff xL = specialJAutomorphismX j₀ θ (constantCoeff x₁) → isTorsionInvariantExpansion p j₀ T φ →
      IsNormalizedSchwarzianSolution (j₀ : K) (coeff 1 φ) φ

def AdaptedExpansionOfSlopeAndLift : Prop :=
  TorsionInvariantExpansionExists → TorsionExpansionPrimeSlope → TorsionExpansionIsAdaptedLift → AdaptedTorsionInvariantExpansion

def QuotientDiscriminantReduction : Prop := cyclicQuotientDiscriminantIdentity → TorsionQuotientDiscriminantIdentity

end ArithmeticResults
