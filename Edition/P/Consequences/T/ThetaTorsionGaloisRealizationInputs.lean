/- Reading edition
Formulates how lattice identities, complex uniformization, Eisenstein series and Galois
compatibility yield algebraic theta values with a compatible torsion basis and explicit
coordinates.
-/

module
public import P.Consequences.S.SplitCartanThetaAndHeightCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def torsionPeriodRepresentative (L : PeriodPair) (p : ℕ) (a : Fin 2 → ZMod p) : ℂ :=
  (((a 0).val : ℂ) * L.ω₁ + ((a 1).val : ℂ) * L.ω₂) / p

def scaledPeriodEisensteinInvariants : Prop :=
  ∀ (τ : ℍ) (μ : ℂ) (L : PeriodPair), μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    L.g₂ = μ ^ 4 * ModularForm.E₄ τ / 12 ∧ L.g₃ = μ ^ 6 * ModularForm.E₆ τ / 216

def normalizedTorsionCubicProduct : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (a : Fin 2 → ZMod p) (X : ℕ → ℂ), 3 ≤ p → IsScaledEisensteinPair W.c₄ W.c₆ τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → a ≠ 0 →
    (∀ k ∈ Finset.Ico 1 p, X k = L.weierstrassP (torsionPeriodRepresentative L p (k • a)) - W.b₂ / 12) →
      (∏ k ∈ Finset.Ico 1 p, importedTwoCubic W (X k)) ^ 2 / W.Δ ^ (p - 1) = discriminantRatio2 τ a

def torsionProductOfLatticeIdentity : Prop := LatticeDiscriminantProduct → scaledPeriodEisensteinInvariants → normalizedTorsionCubicProduct

def uniformizedTorsionBasisExists : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (L : PeriodPair), W.Δ ≠ 0 → 3 ≤ p →
    IsScaledEisensteinPair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → ∃ e, IsTorsionBasis W p e ∧ ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) = L.weierstrassP (torsionPeriodRepresentative L p a) - ι (algebraMap F _ W.b₂) / 12 ∧
        L.derivWeierstrassP (torsionPeriodRepresentative L p a) ≠ 0

def torsionBasisOfUniformization : Prop := GeometricTorsionProductIdentity → ComplexUniformization3 → scaledPeriodEisensteinInvariants → uniformizedTorsionBasisExists

def complexAutomorphismExtension : Prop :=
  ∀ (K : Type) [Field K] (ι : K →+* ℂ) (σ : K ≃+* K), ∃ σ' : ℂ ≃+* ℂ, ∀ x, σ' (ι x) = ι (σ x)

def finiteOrbitDescent : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (w : ℂ) (S : Finset ℂ),
    (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ w ∈ S) → ∃ y, ι y = w

def finiteOrbitDescentOfExtension : Prop := complexAutomorphismExtension → finiteOrbitDescent

def integralThetaEtaModularForms : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → admissibleParams p n s k → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ →
      ∃ g : (Fin 3 → ZMod p) → ModularForm (Gamma p) k, (∀ x τ, g x τ = etaTwist κ s τ x) ∧
        ∀ x m, ∃ c : ℤ, (qExpansion p (g x)).coeff m = c

def thetaFormsOfTransformationExpansion : Prop := ThetaEtaTransformationAndExpansion → integralThetaEtaModularForms

def eisensteinTorsionCoordinateIdentities : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (g₃ : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3) (gFive : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5),
    3 ≤ p → μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    (∀ a τ', (2 * π * Complex.I) ^ 3 * g₃ a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 3 v τ' else 0) →
    (∀ a τ', (2 * π * Complex.I) ^ 5 * gFive a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 5 v τ' else 0) →
      (∀ a (γ : SL(2, ℤ)), (g₃ a : ℍ → ℂ) ∣[(3 : ℤ)] γ =
        g₃ (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a (γ : SL(2, ℤ)), (gFive a : ℍ → ℂ) ∣[(5 : ℤ)] γ =
        gFive (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      ∀ a, a ≠ 0 →
        L.derivWeierstrassP (torsionPeriodRepresentative L p a) = 2 * Complex.I * p ^ 3 * μ ^ 3 * g₃ a τ ∧
          L.weierstrassP (torsionPeriodRepresentative L p a) * g₃ a τ = -(p ^ 2 * μ ^ 2 * gFive a τ)

def thetaTorsionGaloisWithCoordinates : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → admissibleParams p n s k →
    IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → IsScaledEisensteinPair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), IsTorsionBasis W p e ∧ (∀ x, ι (f x) = μ ^ k * etaTwist κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, galoisAction W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = tensorAction ρ g (fun y => ι (f y)) x) ∧
        ∀ L : PeriodPair, L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
          ι ((e a).xRep 0) = L.weierstrassP (torsionPeriodRepresentative L p a) - ι (algebraMap F _ W.b₂) / 12

def thetaRealizationOfDetailedInputs : Prop :=
  ModularValueGaloisCompatibility → EisensteinFormsWithGaloisAction → ThetaEtaTransformationAndExpansion → integralThetaEtaModularForms → uniformizedTorsionBasisExists →
    complexAutomorphismExtension → finiteOrbitDescent → eisensteinTorsionCoordinateIdentities → thetaTorsionGaloisWithCoordinates

def thetaRealizationOfModularInputs : Prop :=
  ModularValueGaloisCompatibility → EisensteinFormsWithGaloisAction → ThetaEtaTransformationAndExpansion → ComplexUniformization3 → GeometricTorsionProductIdentity → thetaTorsionGaloisWithCoordinates

def thetaProductOfRealizationAndCubic : Prop :=
  thetaTorsionGaloisWithCoordinates → normalizedTorsionCubicProduct → ThetaTorsionGaloisCompatibility

def forgetThetaTorsionCoordinates : Prop := thetaTorsionGaloisWithCoordinates → ThetaTorsionGaloisRealization

def thetaProductOfCombinedInputs : Prop :=
  thetaRealizationOfModularInputs → torsionProductOfLatticeIdentity → scaledPeriodEisensteinInvariants → thetaProductOfRealizationAndCubic →
    ThetaTorsionCompatibilityOfModularData

end ArithmeticResults
