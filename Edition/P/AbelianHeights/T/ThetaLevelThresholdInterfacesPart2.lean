/- Reading edition
Defines reduction-theory constants for positive definite matrices and a chain of threshold
and level predicates for frame nonvanishing, theta-null decay, closure, zero-locus, cone
parametrization and theta product spanning, plus implications between them.
-/

module
public import P.AbelianHeights.F.FaltingsHeightUpperBoundsPart2
public import P.AbelianHeights.T.ThetaStructureRoadmapStatements
public import P.AbelianHeights.T.ThetaFrameConeIdealAndClosure
public import P.AbelianHeights.P.PositiveFormsAndIntegralCongruence
public import P.AbelianHeights.T.ThetaJacobianLocalInterfacesPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

open Matrix Complex MvPolynomial

variable {g M : ℕ}

def MinkowskiProductBound (C : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < C g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ ∏ i, integralCongruence2 Y U i i ≤ C g * Y.det

def hermiteBound (g : ℕ) : ℝ :=
  (4 / 3 : ℝ) ^ (g * (g - 1) / 2)

def MinkowskiProductBoundHolds : Prop :=
  MinkowskiProductBound hermiteBound

def ReducedQuadraticLowerBound (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c g * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def reducedLowerConstant (C : ℕ → ℝ) (g : ℕ) : ℝ :=
  1 / (C g * (g.factorial * g + 1))

def ReducedLowerBoundFromProduct : Prop :=
  ∀ C : ℕ → ℝ, MinkowskiProductBound C → ReducedQuadraticLowerBound (reducedLowerConstant C)

def SiegelDomainFromReduction : Prop :=
  ∀ c : ℕ → ℝ, symplecticActionWellDefined2 → ReducedQuadraticLowerBound c → maxImDetAttained →
    SiegelReductionConstant fun g => min (c g) (1 / 2)

def secondMomentLatticeSum (g : ℕ) (c : ℝ) : ℝ :=
  ∑' m : Fin g → ℤ, (∑ i, (m i : ℝ) ^ 2) *
    Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (m i : ℝ) ^ 2))

def frameThreshold (g : ℕ) (c : ℝ) : ℕ :=
  ⌊4 * g / c ^ 2 + 4 * (Fintype.card (Option (SymmetricIndex g)) + 1) *
    ((2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) *
      secondMomentLatticeSum g c) + 1⌋₊ + 1

def FrameNonvanishingThreshold (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
      ∃ f : Frame g M, thetaFrameDeterminant M τ f ≠ 0

def FrameNonvanishingThresholdHolds : Prop :=
  FrameNonvanishingThreshold frameThreshold

def FrameNonvanishingLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∃ f : Frame g M, thetaFrameDeterminant M τ f ≠ 0

def FrameLevelFromThreshold : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), symplecticActionWellDefined2 → SiegelReductionConstant c →
    FrameNonvanishingThreshold M₁ → frameNonvanishingInvariance →
      FrameNonvanishingLevel fun g => 2 * max (M₁ g (c g)) 1

def latticeGaussianSum (g : ℕ) (c : ℝ) : ℝ :=
  ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))

def decayThreshold (g : ℕ) (c : ℝ) : ℕ :=
  ⌊2 * latticeGaussianSum g c / (Real.pi * c ^ 2 / 4)⌋₊ + 2

def ThetaNullDecayThreshold (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
      (∃ c' : ThetaCharacteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
      (∀ c' : ThetaCharacteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
      ∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T →
        ‖eval (thetaConstantVector M τ) (characteristicMonomial T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def ThetaNullDecayHolds : Prop :=
  ThetaNullDecayThreshold decayThreshold

def ClosureNonvanishingLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (thetaConstantCone g M),
      (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧ eval x (characteristicMonomial T) ≠ 0) →
        x ∈ thetaConstantCone g M

def ClosureLevelFromDecay : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), symplecticActionWellDefined2 → SiegelReductionConstant c →
    thetaFunctionTransformationLaw → thetaConstantLocalSmoothness → ThetaNullDecayThreshold M₁ →
      ClosureNonvanishingLevel fun g => 2 * max (M₁ g (c g)) 1

def ZeroLocusNonvanishingLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (thetaConstantVanishingIdeal g M),
      (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧ eval x (characteristicMonomial T) ≠ 0) →
        x ∈ thetaConstantCone g M

def ZeroLocusLevelFromClosure : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, thetaVanishingIdealPrime2 → thetaAlgebraicDependence → FrameNonvanishingLevel L₁ →
    thetaConstantLocalSmoothness → ClosureNonvanishingLevel L₂ → PrimitivePresentationExists →
      DiscriminantNonvanishingDense → SeparableCoverConnected → ImmersionImageOpenInZeroLocus →
        ZeroLocusNonvanishingLevel fun g => L₁ g * L₂ g

def ConeClosureLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (thetaConeSet g M),
      (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧
        eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0) → x ∈ thetaConeSet g M

def ConeClosureLevelFromDecay : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), symplecticActionWellDefined2 → SiegelReductionConstant c →
    thetaFrameTransformationLaw → thetaConstantLocalSmoothness → frameValuesSmooth → ThetaNullDecayThreshold M₁ →
      ConeClosureLevel fun g => 2 * (M₁ g (c g) + 1)

def ConeZeroLocusLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (thetaConeIdeal g M),
      (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧
        eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0) → x ∈ thetaConeSet g M

def ConeZeroLocusFromClosure : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, thetaConeIdealPrime → algebraicDependenceInCone →
    FrameNonvanishingLevel L₁ → thetaConstantLocalSmoothness → frameValuesSmooth →
      ConeClosureLevel L₂ → PrimitivePresentationExists → DiscriminantNonvanishingDense →
        SeparableCoverConnected → ImmersionImageOpenInZeroLocus → ConeZeroLocusLevel fun g => L₁ g * L₂ g

def ConeParametrizationLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∃ h : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ,
      (∃ τ, sourceSiegel τ ∧ eval (thetaFrameCoordinates M τ) h ≠ 0) ∧
      ∀ x : ThetaCharacteristic g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ,
          (∀ τ, sourceSiegel τ → eval (thetaFrameCoordinates M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, sourceSiegel τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * thetaConstant M τ c)
            (fun f => s ^ thetaFrameExponent g * thetaFrameDeterminant M τ f)

def ConeParametrizationFromZeroLocus : Prop :=
  ∀ L : ℕ → ℕ, ConeZeroLocusLevel L → completeSystemMonomialNonzero →
    ConeParametrizationLevel fun g => 4 * L g

def DominantTermThreshold (K : ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    isMinkowskiReduced c τ → ∀ κ : ℝ, K g c ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def dominantTermConstant (g : ℕ) (c : ℝ) : ℝ :=
  (2 * g + 1) / c ^ 2

def DominantTermHolds : Prop :=
  DominantTermThreshold dominantTermConstant

def ProductSpanThreshold (N₀ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ a b : ℕ, N₀ g c ≤ a → N₀ g c ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
      ∀ F : (Fin g → ℂ) → ℂ, isThetaFunctionOfLevel (a + b) τ F → F ∈ productSpan2 a b τ

def ProductSpanFromDominant : Prop :=
  ∀ K : ℕ → ℝ → ℝ, thetaCharacteristicIsTheta → thetaFunctionsSpannedByBasis2 → thetaProductAdditionFormula →
    DominantTermThreshold K → ProductSpanThreshold fun g c => ⌈2 * K g c⌉₊ + 1

def UniformProductSpanLevel (N₀ : ℕ → ℕ) : Prop :=
  ∀ g a b : ℕ, N₀ g ≤ a → N₀ g ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ F : (Fin g → ℂ) → ℂ, isThetaFunctionOfLevel (a + b) τ F → F ∈ productSpan2 a b τ

def UniformProductSpanFromSiegel : Prop :=
  ∀ (c : ℕ → ℝ) (N₀ : ℕ → ℝ → ℕ), symplecticActionWellDefined2 → SiegelReductionConstant c →
    ProductSpanThreshold N₀ → thetaLevelTransformation →
      UniformProductSpanLevel fun g => max (N₀ g (c g)) 1

end ArithmeticCore.AbelianHeights2.FaltingsHeightBounds
