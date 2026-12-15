/- Reading edition
Defines chart immersion, local covering, compact preimage, local lifting, decay and theta
transformation predicates, and states implications assembling them into Jacobian
invariance and Galois descent steps.
-/

module
public import P.AbelianHeights.F.FaltingsHeightUpperBounds
public import P.AbelianHeights.T.ThetaJacobianDescentCriteria
public import P.AbelianHeights.S.ScaledThetaTopologyHypotheses
public import P.AbelianHeights.T.ThetaTransformationFormulaStatement
public import P.AbelianHeights.T.ThetaMultiplierDeterminantStatement
public import P.AbelianHeights.P.ProjectiveThetaRigidityCriteria
public import P.AbelianHeights.T.ThetaStructureRoadmapStatements
public import P.AbelianHeights.T.ThetaJacobianLocalInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

open MvPolynomial Matrix

def ThetaChartImmersion (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), sourceSiegel τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : SymmetricIndex g → ℂ, ‖t‖ < ε → sourceSiegel (perturbedPeriod τ t)) ∧
    ContDiffOn ℂ 1 (perturbedThetaMap M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
    Function.Injective (fderiv ℂ (perturbedThetaMap M τ) (0, z₀, 1, 1))

def ZeroLocusLocallyCovered (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), sourceSiegel τ →
    (∃ c, thetaSeries M τ z₀ c ≠ 0) →
    ∀ U ∈ nhds ((0, z₀, 1, 1) : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
      ∃ O ∈ nhds (thetaConstantsAndValues M τ z₀),
        zeroLocus ℂ (thetaImageVanishingIdeal g M) ∩ O ⊆ perturbedThetaMap M τ '' U

def LocalCompactPreimage (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), sourceSiegel τ →
    (∃ c, thetaSeries M τ z₀ c ≠ 0) →
    ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
      (∀ p ∈ K, sourceSiegel p.1) ∧ ∃ O ∈ nhds (thetaConstantsAndValues M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), sourceSiegel τ' →
          scaledThetaConstantsAndValues M τ' z s r ∈ O →
          ∃ p ∈ K, scaledThetaConstantsAndValues M p.1 p.2.1 p.2.2.1 p.2.2.2 = scaledThetaConstantsAndValues M τ' z s r

def LocalLiftApprox (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), sourceSiegel τ →
    (∃ c, thetaSeries M τ z₀ c ≠ 0) →
    ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, sourceSiegel p.1 →
      scaledThetaConstantsAndValues M p.1 p.2.1 p.2.2.1 p.2.2.2 = thetaConstantsAndValues M τ z₀ →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, sourceSiegel q.1 →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), sourceSiegel τ'' ∧
          scaledThetaConstantsAndValues M τ'' z' s' r' = scaledThetaConstantsAndValues M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def ThetaNullDecayFrom (g : ℕ) (c : ℝ) (M₁ : ℕ) : Prop :=
  ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
      (∃ c' : ThetaCharacteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
      (∀ c' : ThetaCharacteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
      ∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T →
        ‖eval (thetaConstantVector M τ) (characteristicMonomial T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def TorsionEquivExtendsAtLevel (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → sourceSiegel τ' →
      (∀ p q, ProjectivelyEqualThetaVectors N τ τ' (scaledPeriodVector τ M p q) (scaledPeriodVector τ' M p q)) →
        ∀ z, ∃ z', ProjectivelyEqualThetaVectors N τ τ' z z'

def ThetaTransformAtLevel (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      IsCongruentToIdentity (M * N) γ → ∃ ε : ThetaCharacteristic g M → ℂ,
        (∀ c c', ThetaCharacteristicCongruent M N c c' → ε c = ε c') ∧
        ∀ τ, sourceSiegel τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, thetaSeries M (siegelAction γ τ) (A *ᵥ z) c = h z * ε c * thetaSeries M τ z c

def ContinuousThetaTransformAtLevel (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      IsCongruentToIdentity (M * N) γ →
      ∃ (ε : ThetaCharacteristic g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', ThetaCharacteristicCongruent M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | sourceSiegel τ} ∧
        ContinuousOn h {x | sourceSiegel x.1} ∧
        ∀ τ, sourceSiegel τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, thetaSeries M (siegelAction γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * thetaSeries M τ z c

def TransformDeterminantNormalized (g K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      IsCongruentToIdentity M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, thetaSeries M (siegelAction γ τ) (A *ᵥ z) c = h z * thetaSeries M τ z c) →
            h 0 ^ 2 * A.det = 1

def RationalJacobianFromDescent : Prop :=
  (∀ g M : ℕ, thetaJacobianCoefficientDescent g M) →
    ∀ g M : ℕ, 0 < M → JacobianIdentityExists g M → RationalJacobianIdentityExists g M

def JacobianGaloisDescent : Prop :=
  (∀ (g M : ℕ) (hM : 0 < M), thetaJacobianGaloisTransform g M hM) → thetaRatioDifferentialModel → thetaFormEvalConstantAE →
    thetaRatiosTranscendenceBasis → positiveLevelThetaNonvanishing → cyclotomicSubfieldInRange → CyclotomicEmbeddingCompatibility →
    EmbeddingExtendsToComplexAut → completeSystemMonomialNonzero →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → RationalJacobianIdentityExists g M → ComplexThetaIdealInBaseChange g M →
      JacobianNonvanishing2 g M → ConjugateJacobianNormalization g M hM

def LocalPresentationFromChart : Prop :=
  completeSystemMonomialNonzero → thetaVanishingIdealPrime → SmoothPointPrimitivePresentation →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → ThetaChartImmersion g M → ZeroLocusLocallyCovered g M →
      LocalPresentationExists g M

def ChartImmersionFromFrame : Prop :=
  PerturbedThetaSmoothness → ∀ g M : ℕ, 0 < M → FrameNonvanishing g M →
    JacobianNonvanishing2 g M → ThetaChartImmersion g M

def LocalCoverFromApprox : Prop :=
  completeSystemMonomialNonzero → ∀ g M : ℕ, 0 < M → 4 ∣ M → ZeroLocusContained g M →
    LocalPreimageApprox g M → ZeroLocusLocallyCovered g M

def ApproxFromCompactLift : Prop :=
  scaledThetaContinuousOn → ∀ g M : ℕ, 0 < M → LocalCompactPreimage g M →
    LocalLiftApprox g M → LocalPreimageApprox g M

def CompactPreimageFromDecay : Prop :=
  scaledThetaContinuousOn → CongruenceThetaTransformation → EvenLevelThetaNonvanishing →
    ∀ (g : ℕ) (c : ℝ), 0 < c → SiegelReducible g c → ∀ M₁ : ℕ, ThetaNullDecayFrom g c M₁ →
      ∀ M : ℕ, 0 < M → 4 ∣ M → M₁ ≤ M → LocalCompactPreimage g M

def LocalLiftFromTransform : Prop :=
  ThetaTorsionProjectiveInvariance → ThetaHolomorphicLift → ThetaLiftConstantPeriodDifferences → AffineOfConstantPeriodDifferences → ThetaProjectiveSeparation →
    SymplecticCongruenceOfAffineLift → ThetaClassNonvanishing →
    ∀ g K K₂ : ℕ, 0 < K → 0 < K₂ → TorsionEquivExtendsAtLevel g 2 K →
      ContinuousThetaTransformAtLevel g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → LocalLiftApprox g M

def JacobianInvarianceFromTransform : Prop :=
  ThetaTorsionProjectiveInvariance → ThetaHolomorphicLift → ThetaLiftConstantPeriodDifferences → AffineOfConstantPeriodDifferences → ThetaProjectiveSeparation →
    SymplecticCongruenceOfAffineLift → ThetaClassNonvanishing → ThetaNonvanishing2 →
    ∀ g K₁ K₂ K₃ : ℕ, 0 < K₁ → 0 < K₂ → 0 < K₃ → TorsionEquivExtendsAtLevel g 2 K₁ →
      ThetaTransformAtLevel g 2 K₂ → TransformDeterminantNormalized g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → ScaledJacobianInvariant g M

end ArithmeticCore.AbelianHeights2.FaltingsHeightBounds
