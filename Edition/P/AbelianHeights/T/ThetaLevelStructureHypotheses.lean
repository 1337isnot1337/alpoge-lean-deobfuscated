/- Reading edition
Defines propositions about level-M symplectic groups on Siegel space, including projective
theta injectivity, trivial stabilizers, smooth charts, primality of the theta ideal and
étaleness of Kummer-type extensions.
-/

module
public import P.AbelianHeights.P.ProjectiveThetaCoordinatesAndCongruences

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix MvPolynomial

def thetaProjectiveDeterminesOrbit (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → sourceSiegel τ' → ProjectivelyEqualThetaConstants M τ τ' →
    ∃ γ, IsProjectiveThetaStabilizer M γ ∧ τ' = siegelAction γ τ

def levelStabilizerTrivial (g M : ℕ) : Prop :=
  ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    IsProjectiveThetaStabilizer M γ → sourceSiegel τ → siegelAction γ τ = τ → γ = 1 ∨ γ = -1

def thetaIdealSmoothCharts (g M : ℕ) [NeZero M] : Prop :=
  (∃ s, IsParitySection s ∧ paritySectionMonomial (g := g) M s ∉ thetaKernelIdeal g M) ∧
    ∀ s, IsParitySection s →
      Algebra.Smooth ℂ
        (Localization.Away (Ideal.Quotient.mk (thetaKernelIdeal g M) (paritySectionMonomial M s)))

def eventualThetaLevelProperties : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ 4 ∣ M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    thetaProjectiveDeterminesOrbit g M ∧ levelStabilizerTrivial g M ∧
      (haveI : NeZero M := ⟨hM.ne'⟩; thetaIdealSmoothCharts g M)

def symplecticActionWellDefined : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → sourceSiegel τ →
      (siegelDenominator γ τ).det ≠ 0 ∧ sourceSiegel (siegelAction γ τ)

def symplecticActionCompatible : Prop :=
  ∀ (g : ℕ) (γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → δ ∈ symplecticGroup (Fin g) ℤ → sourceSiegel τ →
      siegelAction (γ * δ) τ = siegelAction γ (siegelAction δ τ) ∧
        siegelAction (-γ) τ = siegelAction γ τ

def stabilizerFiniteOrder : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → sourceSiegel τ → siegelAction γ τ = τ →
      ∃ k : ℕ, 0 < k ∧ γ ^ k = 1

def congruenceTorsionFree : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (γ : Matrix ι ι ℤ) (n k : ℕ), 3 ≤ n → 0 < k →
    γ ^ k = 1 → IsCongruentToIdentity n γ → γ = 1

def levelCongruenceModThree (g M : ℕ) : Prop :=
  ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, IsProjectiveThetaStabilizer M γ →
    IsCongruentToIdentity 3 γ ∨ IsCongruentToIdentity 3 (-γ)

def thetaConstantSliceDifferentiable : Prop :=
  ∀ (g M : ℕ) (c : ThetaCharacteristic g M) (τ Δ : Matrix (Fin g) (Fin g) ℂ), Δ.IsSymm →
    DifferentiableOn ℂ (fun t : ℂ => thetaConstant M (τ + t • Δ) c) {t | sourceSiegel (τ + t • Δ)}

def thetaIdealIsPrime : Prop :=
  ∀ g M : ℕ, (thetaKernelIdeal g M).IsPrime

def thetaPrimeOfDifferentiable : Prop :=
  thetaConstantSliceDifferentiable → thetaIdealIsPrime

def kummerSingleEtale : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (w : B) (u : A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) → IsUnit u →
      algebraMap A B u = w ^ k → Algebra.adjoin A {w} = ⊤ → Algebra.Etale A B

def kummerCoverEtale : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (ι : Type) [Finite ι] (w : ι → B) (u : ι → A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) →
      (∀ i, algebraMap A B (u i) = w i ^ k) → Ideal.span (Set.range u) = ⊤ →
      (∀ i j, ∃ (a : A) (n : ℕ), algebraMap A B (u i ^ n) * w j = algebraMap A B a * w i) →
      Algebra.adjoin A (Set.range w) = ⊤ → Algebra.Etale A B

def kummerCoverOfSingle : Prop :=
  kummerSingleEtale → kummerCoverEtale

end ArithmeticCore.AbelianHeights2
