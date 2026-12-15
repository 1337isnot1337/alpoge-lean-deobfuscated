/- Reading edition
Defines weighted ternary lattice shell sums by residue class and formulates reductions
linking their nonvanishing after specialization to theta sums at poles of j.
-/

module
public import P.Consequences.E.ExceptionalSubgroupsAndThetaNonvanishing

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def thetaShellSum (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (x : Fin 3 → ZMod p) : ℤ :=
  ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def ThetaNonvanishingOfShellReduction : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → admissibleParams p n s k → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ →
    (∀ (γ : SL(2, ZMod p)) (K : Type) [Field K] (χ : cyclotomicIntegers p →+* K)
      (u : (Fin 3 → ZMod p) → cyclotomicIntegers p), χ p ≠ 0 →
      (∀ x, (u x : ℂ) = p ^ 6 * ∑ g ∈ S, tensorAction ρ (g * γ) (fun y => (thetaShellSum n κ y : ℂ)) x) →
        ∃ x, χ (u x) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → ∑ g ∈ S, tensorAction ρ g (thetaComponent κ τ) ≠ 0

def ThetaShellCriterionReduction : Prop := ThetaEtaTransformationAndExpansion → NonarchimedeanModularValueBound → ThetaNonvanishingOfShellReduction

def ThetaShellNonvanishingImplication : Prop :=
  ThetaNonvanishingOfShellReduction → ExceptionalQuadraticSumNonvanishing → ThetaEtaTransformationAndExpansion → NonarchimedeanThetaSumNonvanishing

def ThetaCharacterNonvanishingReduction : Prop := ThetaNonvanishingOfShellReduction → QuadraticCharacterSumNonvanishing → ThetaEtaTransformationAndExpansion → ThetaSumNonvanishingAtJPole

end ArithmeticResults
