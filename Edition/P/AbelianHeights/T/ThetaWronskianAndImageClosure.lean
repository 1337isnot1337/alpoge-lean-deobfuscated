/- Reading edition
Defines the theta Wronskian determinant and the image of theta constants and values with
its vanishing ideal, then states reductions for Wronskian nonvanishing, primality and
recovering points of the closure.
-/

module
public import P.AbelianHeights.T.ThetaStructureRoadmapStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

variable {g : ℕ}

def thetaWronskianDet (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → ThetaCharacteristic g M) : ℂ :=
  (Matrix.of fun s t : Option (Fin g) =>
    t.elim (thetaSeries M τ z (I s)) fun j =>
      fderiv ℂ (fun w => thetaSeries M τ w (I s)) z (Pi.single j 1)).det

def thetaPointImage (g M : ℕ) : Set (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ ∧ ∃ (z : Fin g → ℂ) (s r : ℂ),
    x = Sum.elim (s • thetaConstantVector M τ) (r • fun c => thetaSeries M τ z c)}

def thetaImageVanishingIdeal (g M : ℕ) : Ideal (MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :=
  vanishingIdeal ℂ (thetaPointImage g M)

def ZariskiClosureCharacteristicRecovery : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M),
      (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧
        eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0) →
      (∃ c : ThetaCharacteristic g M, x (Sum.inr c) ≠ 0) → x ∈ thetaPointImage g M

def PerturbedThetaSmoothness : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : SymmetricIndex g → ℂ, ‖t‖ < ε → sourceSiegel (perturbedPeriod τ t)) ∧
    ∀ c : ThetaCharacteristic g M,
      ContDiffOn ℂ 1 (fun p : (SymmetricIndex g → ℂ) × (Fin g → ℂ) =>
        thetaSeries M (perturbedPeriod τ p.1) p.2 c) (Metric.ball 0 ε ×ˢ Set.univ)

def ReducedWronskianNonvanishing : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → ThetaCharacteristic g M, thetaWronskianDet M τ z I ≠ 0

def WronskianNonvanishingAtLevel : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → ThetaCharacteristic g M, thetaWronskianDet M τ z I ≠ 0

def WronskianNonvanishingReduction : Prop :=
  symplecticActionWellDefined2 → siegelReductionExists → thetaFunctionTransformationLaw → PerturbedThetaSmoothness →
    ReducedWronskianNonvanishing → WronskianNonvanishingAtLevel

def ClosureCharacteristicRecovery : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (thetaPointImage g M),
      (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧
        eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0) →
      (∃ c : ThetaCharacteristic g M, x (Sum.inr c) ≠ 0) → x ∈ thetaPointImage g M

def ClosureRecoveryReduction : Prop :=
  symplecticActionWellDefined2 → siegelReductionExists → thetaFunctionTransformationLaw → PerturbedThetaSmoothness →
    reducedThetaUniformBounds → levelTwoThetaNonvanishing → ClosureCharacteristicRecovery

def ThetaVanishingIdealPrime : Prop :=
  ∀ g M : ℕ, (thetaImageVanishingIdeal g M).IsPrime

def SmoothnessImpliesIdealPrime : Prop :=
  PerturbedThetaSmoothness → ThetaVanishingIdealPrime

def ThetaImageAlgebraicDependence : Prop :=
  ∀ (g M : ℕ)
    (q : Fin (g * (g + 1) / 2 + g + 3) → MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + g + 3)) ℂ, R ≠ 0 ∧ aeval q R ∈ thetaImageVanishingIdeal g M

def ZariskiRecoveryAssembly : Prop :=
  ThetaVanishingIdealPrime → ThetaImageAlgebraicDependence → frameNonvanishing →
    WronskianNonvanishingAtLevel → thetaConstantLocalSmoothness → PerturbedThetaSmoothness → ClosureCharacteristicRecovery →
      PrimitivePresentationExists → DiscriminantNonvanishingDense → SeparableCoverConnected →
        ImmersionImageOpenInZeroLocus → ZariskiClosureCharacteristicRecovery

end ArithmeticCore.AbelianHeights2
