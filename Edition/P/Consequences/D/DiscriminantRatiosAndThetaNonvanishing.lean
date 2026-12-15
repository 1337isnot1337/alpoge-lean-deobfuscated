/- Reading edition
Defines modular form and Fourier coefficient requirements for discriminant ratios, a local
criterion for nonvanishing of theta sums, and implications connecting these statements.
-/

module
public import P.Consequences.S.SplitCartanThetaAndHeightCriteria
public import P.Consequences.T.ThetaKernelModularityInputs

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def DiscriminantRatioModularForms : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∃ e : (Fin 2 → ZMod p) → ModularForm (Gamma p) ((12 * (p - 1) : ℕ) : ℤ),
      (∀ a τ, a ≠ 0 → e a τ = ModularForm.discriminant τ ^ (p - 1) * discriminantRatio2 τ a) ∧
      (∀ a (γ : SL(2, ℤ)), a ≠ 0 → ((e a : ℍ → ℂ) ∣[((12 * (p - 1) : ℕ) : ℤ)] γ) =
        e (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a i, a ≠ 0 → (p : ℂ) ^ 12 * (qExpansion p (e a)).coeff i ∈ cyclotomicIntegers p) ∧
      ∀ a, a ≠ 0 → (qExpansion p (e a)).coeff 0 = if a 0 = 0 then ((p : ℂ) ^ 12)⁻¹ else 0

def RatioFormsOfSlashFamily : Prop := ModularFormFromSlashFamily → DiscriminantRatioModularForms

def LocalThetaSumNonvanishing : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p)
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j x y : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → admissibleParams p n s k → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ →
    c ≠ 0 → a ≠ 0 → b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b →
    (∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0 →
      ∀ (K : Type) [Field K] (χ : cyclotomicIntegers p →+* K)
      (u : (Fin 3 → ZMod p) → cyclotomicIntegers p), χ p ≠ 0 →
      (∀ z, (u z : ℂ) = p ^ 6 * ∑ g ∈ S, tensorAction ρ (g * γ) (fun y => (thetaShellSum n κ y : ℂ)) z) →
        ∃ z, χ (u z) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
    φ x = discriminantRatio2 τ a + discriminantRatio2 τ b → φ y = discriminantRatio2 τ a * discriminantRatio2 τ b →
    1 < w.valuation F j → w.valuation F (p : F) = 1 → w.valuation F x < 1 →
    w.valuation F y < 1 → ∑ g ∈ S, tensorAction ρ g (thetaComponent κ τ) ≠ 0

def LocalThetaNonvanishingOfModularInputs : Prop :=
  ThetaEtaTransformationAndExpansion → NonarchimedeanModularValueBound → DiscriminantRatioModularForms → ThetaKernelQExpansionData → ModularFormFromSlashFamily →
    ExistsPlaceExtensionWithRoots → NonarchimedeanRootUnityCombination → CyclotomicReductionCharacter → LocalThetaSumNonvanishing

def LocalThetaNonvanishingReduction : Prop :=
  LocalThetaSumNonvanishing → SplitNormalizerCharacterNonvanishing → ThetaEtaTransformationAndExpansion → SplitThetaNonvanishingAwayFromP

end ArithmeticResults
