/- Reading edition
Formulates criteria linking theta translations, torsion sampling, projective separation
and holomorphic lifting to affine rigidity and symplectic congruence transformations.
-/

module
public import P.AbelianHeights.T.ThetaLevelStructureHypotheses

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix MvPolynomial Complex

variable {g : ℕ}

def thetaVector (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ThetaCharacteristic g N → ℂ :=
  fun c => thetaSeries N τ z c

def periodVector2 (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (τ *ᵥ fun j => (p j : ℂ)) + fun j => (q j : ℂ)

def scaledPeriodVector (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (K : ℂ)⁻¹ • periodVector2 τ p q

def ProjectivelyEqualThetaVectors (N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ thetaVector N τ' z' = κ • thetaVector N τ z

def ThetaCharacteristicCongruent (M N : ℕ) (c c' : ThetaCharacteristic g M) : Prop :=
  ∀ j, ((M / N : ℕ) : ℤ) ∣ ((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ) ∧
    ((M / N : ℕ) : ℤ) ∣ ((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ)

def ThetaTranslationFormula : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : ThetaCharacteristic g N), τ.IsSymm →
    thetaSeries N τ (z + periodVector2 τ p q) c =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        thetaSeries N τ z c

def ThetaTorsionProjectiveInvariance : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ), 0 < M → N ∣ M →
    τ.IsSymm → τ'.IsSymm → ProjectivelyEqualThetaConstants M τ τ' →
      ProjectivelyEqualThetaVectors N τ τ' (scaledPeriodVector τ M p q) (scaledPeriodVector τ' M p q)

def ThetaNonvanishing2 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → sourceSiegel τ →
    thetaVector N τ z ≠ 0

def ThetaProjectiveSeparation : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 2 ≤ N → sourceSiegel τ →
    ProjectivelyEqualThetaVectors N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • periodVector2 τ p q

def ThetaFirstJetIndependence : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → sourceSiegel τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (thetaVector N τ z) fun j c =>
        fderiv ℂ (fun w => thetaSeries N τ w c) z (Pi.single j 1)

def EvenLevelThetaNonvanishing : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → sourceSiegel τ →
    thetaVector N τ z ≠ 0

def EvenLevelThetaFirstJetIndependence : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → sourceSiegel τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (thetaVector N τ z) fun j c =>
        fderiv ℂ (fun w => thetaSeries N τ w c) z (Pi.single j 1)

def EvenLevelThetaTorsionSampling : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (ThetaCharacteristic g N) ℂ), sourceSiegel τ →
      G.IsHomogeneous k → (∀ p q, eval (thetaVector N τ (scaledPeriodVector τ m p q)) G = 0) →
        ∀ z, eval (thetaVector N τ z) G = 0

def ThetaTorsionSampling : Prop :=
  ∀ g N k : ℕ, 2 ≤ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (ThetaCharacteristic g N) ℂ), sourceSiegel τ →
      G.IsHomogeneous k → (∀ p q, eval (thetaVector N τ (scaledPeriodVector τ m p q)) G = 0) →
        ∀ z, eval (thetaVector N τ z) G = 0

def ThetaImageHomogeneousEquations : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ y : ThetaCharacteristic g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (ThetaCharacteristic g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (thetaVector N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • thetaVector N τ z

def ThetaImageInclusionFromTorsion : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → sourceSiegel τ' →
      (∀ p q, ProjectivelyEqualThetaVectors N τ τ' (scaledPeriodVector τ M p q) (scaledPeriodVector τ' M p q)) →
        ∀ z, ∃ z', ProjectivelyEqualThetaVectors N τ τ' z z'

def ThetaSamplingImpliesImageInclusion : Prop :=
  ThetaTorsionSampling → ThetaNonvanishing2 → ThetaImageHomogeneousEquations → ThetaImageInclusionFromTorsion

def ThetaHolomorphicLift : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), 2 ≤ N → sourceSiegel τ → sourceSiegel τ' →
    (∀ z, ∃ z', ProjectivelyEqualThetaVectors N τ τ' z z') →
      ∃ F : (Fin g → ℂ) → Fin g → ℂ, Differentiable ℂ F ∧ ∀ z, ProjectivelyEqualThetaVectors N τ τ' z (F z)

def ThetaEmbeddingImpliesLift : Prop :=
  ThetaProjectiveSeparation → ThetaFirstJetIndependence → ThetaNonvanishing2 → ThetaHolomorphicLift

def ThetaLiftConstantPeriodDifferences : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 2 ≤ N →
    sourceSiegel τ → sourceSiegel τ' → Continuous F → (∀ z, ProjectivelyEqualThetaVectors N τ τ' z (F z)) →
      ∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z,
        F (z + (N : ℂ) • periodVector2 τ p q) = F z + μ

def ThetaTranslationImpliesLiftPeriods : Prop :=
  ThetaTranslationFormula → ThetaProjectiveSeparation → ThetaLiftConstantPeriodDifferences

def AffineOfConstantPeriodDifferences : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 0 < K → sourceSiegel τ →
    Differentiable ℂ F →
    (∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z, F (z + (K : ℂ) • periodVector2 τ p q) = F z + μ) →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, F z = R *ᵥ z + b

def SymplecticCongruenceOfAffineLift : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 2 ≤ N → 0 < M → N ∣ M → sourceSiegel τ → sourceSiegel τ' →
    (∀ z, ProjectivelyEqualThetaVectors N τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ scaledPeriodVector τ M p q + b = scaledPeriodVector τ' M p q + (N : ℂ) • periodVector2 τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      IsCongruentToIdentity (M * N) γ ∧ τ' = siegelAction γ τ

def ThetaCongruencePhaseLaw : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      IsCongruentToIdentity (M * N) γ → ∃ ε : ThetaCharacteristic g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', ThetaCharacteristicCongruent M N c c' → ε c = ε c') ∧
        ∀ τ, sourceSiegel τ → ∃ κ : ℂ, κ ≠ 0 ∧
          ∀ c, thetaConstant M (siegelAction γ τ) c = κ * ε c * thetaConstant M τ c

def ThetaClassNonvanishing : Prop :=
  ∀ (g N M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M), 2 ≤ N → 0 < M →
    N ∣ M → sourceSiegel τ → ∃ c', ThetaCharacteristicCongruent M N c c' ∧ thetaConstant M τ c' ≠ 0

def ThetaVectorImpliesClassNonvanishing : Prop :=
  ThetaNonvanishing2 → ThetaClassNonvanishing

end ArithmeticCore.AbelianHeights2
