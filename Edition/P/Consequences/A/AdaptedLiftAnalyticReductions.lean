/- Reading edition
Defines the analytic inputs used to show torsion-invariant expansions at j = 0 or 1728 are
adapted lifts, including analytic torsion families, uniformization near elliptic points
and uniqueness of series composition.
-/

module
public import P.Consequences.S.SpecialJTorsionInvariantExpansion
public import P.Consequences.A.AdaptedLiftAnalyticNonvanishingInputs
public import P.Consequences.T.ThetaTorsionGaloisRealizationInputs

@[expose] public section

namespace ArithmeticResults

open StatementData PowerSeries WeierstrassCurve Filter Topology
open scoped Classical

def SpecialJExpansionIsAdaptedLift : Prop :=
  ∀ (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ) (T : (specialJLaurentCurve ℂ j₀).toAffine.Point)
    (x₁ xL : ℂ⟦X⟧) (φ : ℂ⟦X⟧), p.Prime → 5 ≤ p →
    SpecialJPrimeNormData p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ xL →
    constantCoeff xL = specialJAutomorphismX j₀ θ (constantCoeff x₁) → isTorsionInvariantExpansion p j₀ T φ →
      IsNormalizedSchwarzianSolution (j₀ : ℂ) (coeff 1 φ) φ

def CountableCharZeroEmbedsInComplex : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [Countable K], Nonempty (K →+* ℂ)

def AdaptedLiftFromEmbedding : Prop :=
  CountableCharZeroEmbedsInComplex → SpecialJExpansionIsAdaptedLift → TorsionExpansionIsAdaptedLift

def TorsionMultiplesAnalyticX : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (specialJLaurentCurve ℂ j₀).toAffine.Point) (x₁ : ℂ⟦X⟧),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
      ∀ k : ℕ, 0 < k → k < p → ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
        (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (taylorSeries2 f)

def AnalyticTorsionFamilyExists : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (specialJLaurentCurve ℂ j₀).toAffine.Point) (f : ℕ → ℂ → ℂ),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0 ∧
      (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (taylorSeries2 (f k))) →
      ∃ (F : ℂ → ℂ) (S : (t : ℂ) → (specialJFamily j₀ t).toAffine.Point),
        AnalyticAt ℂ F 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (taylorSeries2 F) = torsionInvariant (specialJLaurentCurve ℂ j₀) p T ∧
        AnalyticAt ℂ (fun t : ℂ ↦ jInv2 (specialJFamily j₀ t)) 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (taylorSeries2 fun t : ℂ ↦ jInv2 (specialJFamily j₀ t)) =
          jInv2 (specialJLaurentCurve ℂ j₀) ∧
        (∀ᶠ t : ℂ in 𝓝[≠] 0, jInv2 (specialJFamily j₀ t) ≠ (j₀ : ℂ)) ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧ F t = torsionInvariant (specialJFamily j₀ t) p (S t) ∧
          ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t

def IsogenyUniformizationAtEllipticPoint : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (S : (t : ℂ) → (specialJFamily j₀ t).toAffine.Point) (f : ℕ → ℂ → ℂ) (a b : ℤ)
    (l : ℕ) (θ : ℂ), j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → SpecialJPrimeNormData p j₀ a b l θ →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0) →
    (∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧
      ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t) →
    (l • S 0).xRep 0 = specialJAutomorphismX j₀ θ ((S 0).xRep 0) →
      ∃ (τ : ℂ → ℂ) (τ₀ : ℂ) (a b c d : ℤ), 0 < τ₀.im ∧
        (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) ∧ ContinuousAt τ 0 ∧
        τ 0 = τ₀ ∧ a * d - b * c = p ∧ complexModularJ τ₀ = j₀ ∧ integerMobiusTransform a b c d τ₀ = τ₀ ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), complexModularJ (τ t) = jInv2 (specialJFamily j₀ t) ∧
          complexModularJ (integerMobiusTransform a b c d (τ t)) = torsionInvariant (specialJFamily j₀ t) p (S t)

def ModularJLocalExpansionAtFixedPoint : Prop :=
  ∀ (j₀ : ℤ) (τ₀ : ℂ) (a b c d : ℤ), j₀ = 0 ∨ j₀ = 1728 → 0 < τ₀.im →
    (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) →
    complexModularJ τ₀ = j₀ → 0 < a * d - b * c → integerMobiusTransform a b c d τ₀ = τ₀ →
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
        (∀ᶠ τ in 𝓝 τ₀, complexModularJ (integerMobiusTransform a b c d τ) = j₀ + ψ (complexModularJ τ - j₀)) ∧
        ∀ᶠ τ in 𝓝[≠] τ₀, complexModularJ τ ≠ j₀

def SeriesCompositionUniqueness : Prop :=
  ∀ (j₀ : ℂ) (F G ψ : ℂ → ℂ) (φ : ℂ⟦X⟧), AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 →
    AnalyticAt ℂ ψ 0 → G 0 = j₀ → (∀ᶠ t in 𝓝[≠] (0 : ℂ), G t ≠ j₀) →
    (∀ᶠ t in 𝓝 (0 : ℂ), F t = j₀ + ψ (G t - j₀)) →
    (∀ μ : ℕ, ∃ g : ℂ⟦X⟧, taylorSeries2 F - C j₀ -
        Polynomial.aeval (taylorSeries2 G - C j₀) (trunc μ φ) = (taylorSeries2 G - C j₀) ^ μ * g) →
      φ = taylorSeries2 ψ

def AdaptedLiftFromAnalyticInputs : Prop :=
  TorsionMultiplesAnalyticX → AnalyticTorsionFamilyExists → IsogenyUniformizationAtEllipticPoint → ModularJLocalExpansionAtFixedPoint →
    SeriesCompositionUniqueness → localJRelationGivesDifferentialEq → analyticSolutionGivesAdaptedLift →
      SpecialJExpansionIsAdaptedLift

def WeierstrassPTorsionContinuity : Prop :=
  ∀ (b₀ b₁ : ℤ) (p : ℕ) (τ₀ : ℂ) (L : ℂ → PeriodPair), 0 < τ₀.im → 0 < p →
    (∀ᶠ τ in 𝓝 τ₀, (L τ).ω₁ = τ ∧ (L τ).ω₂ = 1) →
    (b₀ * τ₀ + b₁) / p ∉ (L τ₀).lattice →
      ContinuousAt (fun τ ↦ (L τ).weierstrassP ((b₀ * τ + b₁) / p)) τ₀

def IsogenyUniformizationReduction : Prop :=
  ComplexUniformization3 → scaledPeriodEisensteinInvariants → normalizedTorsionCubicProduct → WeierstrassPTorsionContinuity →
    IsogenyUniformizationAtEllipticPoint

end ArithmeticResults
