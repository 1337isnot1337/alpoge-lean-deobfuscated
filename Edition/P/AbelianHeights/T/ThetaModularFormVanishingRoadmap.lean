/- Reading edition
States transformation laws, Fourier order conditions, maximum principles and dimension
bounds for theta polynomials, and assembles them into implications yielding weighted
vanishing, dimension bounds and algebraic dependence.
-/

module
public import P.AbelianHeights.S.SiegelThetaCoordinateRingFramework

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

def IsPositiveSemidefiniteIndex {g : ℕ} (T : SymmetricIndex g → ℤ) : Prop :=
  ∀ x : Fin g → ℝ, 0 ≤ ∑ p : SymmetricIndex g, (T p : ℝ) * x p.1.1 * x p.1.2

def indexTrace {g : ℕ} (T : SymmetricIndex g → ℤ) : ℤ :=
  ∑ j : Fin g, T ⟨(j, j), le_refl j⟩

def thetaTransformationLaw : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T → isCompleteCharacteristicSystem M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧
          ∀ c, thetaConstant M (symplecticAction2 γ τ) c = h * ζ c * thetaConstant M τ (σ c)

def thetaFrameTransformationLaw : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T → isCompleteCharacteristicSystem M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧
          (∀ c, thetaConstant M (symplecticAction2 γ τ) c = h * ζ c * thetaConstant M τ (σ c)) ∧
          ∀ f : Frame g M, thetaFrameDeterminant M (symplecticAction2 γ τ) f =
            h ^ thetaFrameExponent g * (∏ s, ζ (f s)) * thetaFrameDeterminant M τ (fun s => σ (f s))

def frameTransformationReduction : Prop :=
  thetaTransformationLaw → weightedThetaDifferentiability → thetaWeightedSeriesIdentities → symplecticActionWellDefined2 →
    thetaConstantNonvanishing → thetaFrameTransformationLaw

def imDetTransformationLaw : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ((symplecticAction2 γ τ).map Complex.im).det =
        (τ.map Complex.im).det / ‖(symplecticDenominator γ τ).det‖ ^ 2

def semidefiniteIndexCountBound : Prop :=
  ∀ g : ℕ, ∃ C : ℝ, ∀ X : ℝ, 0 ≤ X → ∃ s : Finset (SymmetricIndex g → ℤ),
    (∀ T, IsPositiveSemidefiniteIndex T → (indexTrace T : ℝ) ≤ X → T ∈ s) ∧
      (s.card : ℝ) ≤ (C * X + 1) ^ (g * (g + 1) / 2)

def homogeneousVanishingFromFourier : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (ThetaCharacteristic g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (SymmetricIndex g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → IsPositiveSemidefiniteIndex T ∧ ρ * k ≤ indexTrace T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
          HasSum (fun T : SymmetricIndex g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : SymmetricIndex g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (eval (fun c => ζ c * thetaConstant M τ (σ c)) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → eval (thetaConstant M τ) G = 0

def weightedVanishingFromFourier : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (thetaFrameWeight g M) k →
    (∀ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (SymmetricIndex g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → IsPositiveSemidefiniteIndex T ∧ ρ * k ≤ indexTrace T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
          HasSum (fun T : SymmetricIndex g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : SymmetricIndex g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (aeval (Sum.elim (fun c => ζ c * thetaConstant M τ (σ c))
              (fun f => (∏ s, ζ (f s)) * thetaFrameDeterminant M τ (fun s => σ (f s)))) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → aeval (thetaFrameCoordinates M τ) G = 0

def homogeneousDimensionBound : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (ThetaCharacteristic g M) ℂ),
    (∀ G ∈ s, G.IsHomogeneous k) →
    LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} =>
      eval (thetaConstant M τ.1) G.1) →
    (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def thetaTransformationReduction : Prop :=
  thetaInversionFormula → thetaTranslationFormula → thetaUnimodularFormula → thetaCharacteristicShifts →
    symplecticGeneratorsClosure → symplecticActionWellDefined2 → thetaTransformationLaw

def weightedVanishingReduction : Prop :=
  thetaFrameTransformationLaw → symplecticActionWellDefined2 → imDetTransformationLaw → minkowskiReductionExists →
    maxImDetAttained → siegelReductionExists → PolynomialThetaTailBound → weightedThetaLocalMajorant → thetaWeightedSeriesIdentities →
      weightedVanishingFromFourier

def homogeneousVanishingReduction : Prop := weightedVanishingFromFourier → homogeneousVanishingFromFourier

def weightedDimensionReduction : Prop :=
  AlgebraicFourierExpansionExists → semidefiniteIndexCountBound → weightedVanishingFromFourier → WeightedDimensionBound

def homogeneousDimensionReduction : Prop :=
  AlgebraicFourierExpansionExists → semidefiniteIndexCountBound → homogeneousVanishingFromFourier → homogeneousDimensionBound

def algebraicDependenceReduction : Prop := homogeneousDimensionBound → thetaAlgebraicDependence

theorem theta_algebraic_dependence_of_inputs (hF : AlgebraicFourierExpansionExists) (hC : semidefiniteIndexCountBound)
    (hV : weightedVanishingFromFourier) (hN : homogeneousVanishingReduction) (hB : homogeneousDimensionReduction)
    (h : algebraicDependenceReduction) : thetaAlgebraicDependence :=
  h (hB hF hC (hN hV))

theorem weighted_dimension_bound_of_inputs (hF : AlgebraicFourierExpansionExists) (hC : semidefiniteIndexCountBound)
    (hV : weightedVanishingFromFourier) (h : weightedDimensionReduction) : WeightedDimensionBound :=
  h hF hC hV

def twistedFrameCoordinates {g M : ℕ} (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ζ : ThetaCharacteristic g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    ThetaCharacteristic g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => ζ c * thetaConstant M τ (σ c))
    (fun f => (∏ s, ζ (f s)) * thetaFrameDeterminant M τ (fun s => σ (f s)))

def hasFourierOrderAtLeast (g L : ℕ) (t : ℝ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∃ a : (SymmetricIndex g → ℤ) → ℂ, (∀ T, a T ≠ 0 → IsPositiveSemidefiniteIndex T ∧ t ≤ indexTrace T) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      HasSum (fun T : SymmetricIndex g → ℤ => a T *
          exp (2 * Real.pi * I * (∑ p : SymmetricIndex g, (T p : ℂ) * τ p.1.1 p.1.2) / L)) (F τ)

def weightedModulus {g : ℕ} (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ :=
  ‖F τ‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4)

def weightedPolynomialTransformationLaw : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      ∃ (σ' : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ' : ThetaCharacteristic g M → ℂ),
        (∀ c, ζ' c ^ (8 * M ^ 2) = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
          ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧
            ∀ (k : ℕ) (G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ),
              G.IsWeightedHomogeneous (thetaFrameWeight g M) k →
              aeval (twistedFrameCoordinates σ ζ (symplecticAction2 γ τ)) G =
                h ^ k * aeval (twistedFrameCoordinates σ' ζ' τ) G

def twistedPolynomialContinuity : Prop :=
  ∀ (g M : ℕ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ)
    (G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ),
    ContinuousOn (fun τ => aeval (twistedFrameCoordinates σ ζ τ) G) {τ | sourceSiegel τ}

def maxModulusAttained : Prop :=
  ∀ (g : ℕ) (c a : ℝ) (ι : Type) [Finite ι] [Nonempty ι]
    (F : ι → Matrix (Fin g) (Fin g) ℂ → ℂ), 0 < c → 0 ≤ a →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, isMinkowskiReduced c (symplecticAction2 γ τ)) →
    (∀ i, ContinuousOn (F i) {τ | sourceSiegel τ}) →
    (∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ i, ∃ j, ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ‖F i (symplecticAction2 γ τ)‖ * ((symplecticAction2 γ τ).map Complex.im).det ^ a =
        ‖F j τ‖ * (τ.map Complex.im).det ^ a) →
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
      isMinkowskiReduced c τ → R ≤ ∑ j, (τ j j).im → ‖F i τ‖ * (τ.map Complex.im).det ^ a ≤ ε) →
    ∃ i, ∃ τ₀ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ₀ ∧ isMinkowskiReduced c τ₀ ∧
      ∀ j (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
        ‖F j τ‖ * (τ.map Complex.im).det ^ a ≤ ‖F i τ₀‖ * (τ₀.map Complex.im).det ^ a

def maximumVanishingCriterion : Prop :=
  ∀ (g L : ℕ) (c : ℝ), 0 < L → 0 < c → ∃ ρ₀ : ℝ, ∀ (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ₀ : Matrix (Fin g) (Fin g) ℂ), 1 ≤ k → hasFourierOrderAtLeast g L (ρ₀ * k) F → sourceSiegel τ₀ →
    isMinkowskiReduced c τ₀ →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → weightedModulus k F τ ≤ weightedModulus k F τ₀) →
    F τ₀ = 0

def homogeneousVanishingAtLevel (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (ThetaCharacteristic g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      hasFourierOrderAtLeast g L (ρ * k) (fun τ => eval (fun c => ζ c * thetaConstant M τ (σ c)) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → eval (thetaConstant M τ) G = 0

def cuspDecayInduction : Prop :=
  ∀ g M L : ℕ, 2 ∣ M → 0 < M → 0 < L → ∀ ρ' : ℝ, homogeneousVanishingAtLevel g M L ρ' →
    ∃ ρ : ℝ, ∀ c : ℝ, 0 < c → ∀ (k : ℕ) (G : MvPolynomial (ThetaCharacteristic (g + 1) M ⊕
      Frame (g + 1) M) ℂ), 1 ≤ k → G.IsWeightedHomogeneous (thetaFrameWeight (g + 1) M) k →
      (∀ (σ : ThetaCharacteristic (g + 1) M ≃ ThetaCharacteristic (g + 1) M)
        (ζ : ThetaCharacteristic (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        hasFourierOrderAtLeast (g + 1) L (ρ * k) (fun τ => aeval (twistedFrameCoordinates σ ζ τ) G)) →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (σ : ThetaCharacteristic (g + 1) M ≃ ThetaCharacteristic (g + 1) M)
        (ζ : ThetaCharacteristic (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
          R ≤ ∑ j, (τ j j).im → weightedModulus k (fun τ => aeval (twistedFrameCoordinates σ ζ τ) G) τ ≤ ε

def weightedVanishingAssembly : Prop :=
  weightedPolynomialTransformationLaw → twistedPolynomialContinuity → symplecticActionWellDefined2 → imDetTransformationLaw → siegelReductionExists →
    maxModulusAttained → maximumVanishingCriterion → cuspDecayInduction → weightedVanishingFromFourier

def polynomialTransformationReduction : Prop := thetaFrameTransformationLaw → weightedPolynomialTransformationLaw

def polynomialContinuityReduction : Prop := thetaAndFrameLineRegularity → polynomialLineRegularity → twistedPolynomialContinuity

def cuspDecayReduction : Prop :=
  weightedThetaLocalMajorant → thetaWeightedSeriesIdentities → PolynomialThetaTailBound → cuspDecayInduction

theorem weighted_vanishing_of_inputs (hIndexJ : thetaFrameTransformationLaw) (hG : thetaAndFrameLineRegularity)
    (hP : polynomialLineRegularity) (hA : symplecticActionWellDefined2) (hI : imDetTransformationLaw)
    (hR : siegelReductionExists)
    (hM : maxModulusAttained) (hL : maximumVanishingCriterion) (hS : weightedThetaLocalMajorant)
    (hD : thetaWeightedSeriesIdentities) (hNonvanish10 : PolynomialThetaTailBound) (hSymplectic3 : polynomialTransformationReduction)
    (hGenerate2 : polynomialContinuityReduction) (hC : cuspDecayReduction) (h : weightedVanishingAssembly) :
    weightedVanishingFromFourier :=
  h (hSymplectic3 hIndexJ) (hGenerate2 hG hP) hA hI hR hM hL (hC hS hD hNonvanish10)

end ArithmeticCore.AbelianHeights2
