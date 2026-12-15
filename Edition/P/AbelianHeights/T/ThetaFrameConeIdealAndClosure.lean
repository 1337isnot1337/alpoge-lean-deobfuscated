/- Reading edition
Defines the cone of scaled theta constants and frame determinants together with its
vanishing ideal, and states primality, algebraic dependence, and closure results on the
locus where a product of theta constants is nonzero.
-/

module
public import P.AbelianHeights.T.ThetaStructureRoadmapStatements
public import P.AbelianHeights.S.SiegelThetaCoordinateRingFramework
public import P.AbelianHeights.T.ThetaModularFormVanishingRoadmap

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

def thetaConeSet (g M : ℕ) : Set (ThetaCharacteristic g M ⊕ Frame g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ ∧ ∃ s : ℂ,
    x = Sum.elim (fun c => s * thetaConstant M τ c) (fun f => s ^ thetaFrameExponent g * thetaFrameDeterminant M τ f)}

def thetaConeIdeal (g M : ℕ) : Ideal (MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ) :=
  vanishingIdeal ℂ (thetaConeSet g M)

def frameValuesSmooth : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : SymmetricIndex g → ℂ, ‖t‖ < ε → sourceSiegel (perturbedPeriod τ t)) ∧
    ∀ f : Frame g M,
      ContDiffOn ℂ 1 (fun t => thetaFrameDeterminant M (perturbedPeriod τ t) f) (Metric.ball 0 ε)

def thetaConeIdealPrime : Prop :=
  ∀ g M : ℕ, (thetaConeIdeal g M).IsPrime

def primeIdealFromSmoothness : Prop :=
  thetaConstantLocalSmoothness → frameValuesSmooth → thetaConeIdealPrime

def algebraicDependenceInCone : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ thetaConeIdeal g M

def algebraicDependenceFromDimBound : Prop :=
  WeightedDimensionBound → algebraicDependenceInCone

def closureOnNonvanishingLocus : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (thetaConeSet g M),
      (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧
        eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0) → x ∈ thetaConeSet g M

def closureFromInputs : Prop :=
  symplecticActionWellDefined2 → siegelReductionExists → thetaFrameTransformationLaw → thetaConstantLocalSmoothness →
    frameValuesSmooth → reducedThetaUniformBounds → closureOnNonvanishingLocus

def zeroLocusOnNonvanishingLocus : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (thetaConeIdeal g M),
      (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧
        eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0) → x ∈ thetaConeSet g M

def zeroLocusFromInputs : Prop :=
  thetaConeIdealPrime → algebraicDependenceInCone → frameNonvanishing →
    thetaConstantLocalSmoothness → frameValuesSmooth → closureOnNonvanishingLocus → PrimitivePresentationExists →
      DiscriminantNonvanishingDense → SeparableCoverConnected → ImmersionImageOpenInZeroLocus → zeroLocusOnNonvanishingLocus

def zeroLocusDescriptionConsequence : Prop :=
  zeroLocusOnNonvanishingLocus → completeSystemMonomialNonzero → GenericPointsAreThetaValues

end ArithmeticCore.AbelianHeights2
