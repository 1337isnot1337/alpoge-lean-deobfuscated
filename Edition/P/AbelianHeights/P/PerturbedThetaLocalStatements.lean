/- Reading edition
Defines the theta map with perturbed period matrix and scaling parameters, and states
immersion, local surjectivity and local primitive presentation properties near smooth
points, plus implications assembling them.
-/

module
public import P.AbelianHeights.T.ThetaJacobianDescentCriteria
public import P.AbelianHeights.T.ThetaProductSurjectivityStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g : ℕ}

def perturbedThetaMap (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) :
    ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ :=
  scaledThetaConstantsAndValues M (perturbedPeriod τ w.1) w.2.1 w.2.2.1 w.2.2.2

def SmoothPointPrimitivePresentation : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (p : ι → ℂ), p ∈ zeroLocus ℂ P → eval p h ≠ 0 →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → Φ w₀ = p → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds p, zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        ∃ (d : ℕ) (𝒢 : PrimitiveElementPresentation ι d), 𝒢.IsGenericProjection P h ∧ eval (𝒢.coordProjection2 p) 𝒢.additional_joint_input_proof ≠ 0

def PerturbedThetaImmersion : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), sourceSiegel τ → ∃ ε : ℝ, 0 < ε ∧
      (∀ t : SymmetricIndex g → ℂ, ‖t‖ < ε → sourceSiegel (perturbedPeriod τ t)) ∧
      ContDiffOn ℂ 1 (perturbedThetaMap M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
      Function.Injective (fderiv ℂ (perturbedThetaMap M τ) (0, z₀, 1, 1))

def PerturbedThetaLocalSurjectivity : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), sourceSiegel τ →
      (∃ c, thetaSeries M τ z₀ c ≠ 0) →
      ∀ U ∈ nhds ((0, z₀, 1, 1) : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
        ∃ O ∈ nhds (thetaConstantsAndValues M τ z₀),
          zeroLocus ℂ (thetaImageVanishingIdeal g M) ∩ O ⊆ perturbedThetaMap M τ '' U

def ImmersionFromWronskianInputs : Prop :=
  frameNonvanishing → WronskianNonvanishingAtLevel → PerturbedThetaSmoothness → PerturbedThetaImmersion

def LocalPresentationsFromInputs : Prop :=
  completeSystemMonomialNonzero → thetaVanishingIdealPrime → PerturbedThetaImmersion → PerturbedThetaLocalSurjectivity →
    SmoothPointPrimitivePresentation → thetaJacobianLocalPresentations

end ArithmeticCore.AbelianHeights2
