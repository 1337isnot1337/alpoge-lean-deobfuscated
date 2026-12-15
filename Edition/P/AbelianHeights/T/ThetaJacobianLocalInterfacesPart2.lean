/- Reading edition
Defines predicates on scaled theta Jacobian invariance, continuity of the descended
Jacobian, local presentations, bihomogeneous Jacobian identities, zero-locus containment,
local approximation, frame nonvanishing and Siegel reducibility.
-/

module
public import P.AbelianHeights.F.FaltingsHeightUpperBoundsPart2
public import P.AbelianHeights.T.ThetaValueLocalApproximation
public import P.AbelianHeights.T.ThetaWronskianAndImageClosure
public import P.AbelianHeights.T.ThetaStructureRoadmapStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

open MvPolynomial Matrix

def ScaledJacobianInvariant (g M : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → ThetaCharacteristic g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
    (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), sourceSiegel τ₁ → sourceSiegel τ₂ →
    scaledThetaConstantsAndValues M τ₁ z₁ s₁ t₁ = scaledThetaConstantsAndValues M τ₂ z₂ s₂ t₂ →
    s₁ ^ 2 * t₁ ^ (g + 1) * thetaWronskianDet M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * thetaWronskianDet M τ₂ z₂ I

def DescendedJacobianContinuous (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → ThetaCharacteristic g M, ContinuousOn (descendedNormalizedThetaJacobian M I) (thetaJacobianLocus g M)

def LocalPresentationExists (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), sourceSiegel τ →
    (∃ c, thetaSeries M τ z₀ c ≠ 0) →
    ∃ (d : ℕ) (𝒢 : PrimitiveElementPresentation (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) d)
      (h : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ),
      𝒢.IsGenericProjection (thetaImageVanishingIdeal g M) h ∧
      (∀ x ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M), eval x h ≠ 0 → x ∈ thetaJacobianLocus g M) ∧
      eval (𝒢.coordProjection2 (thetaConstantsAndValues M τ z₀)) 𝒢.additional_joint_input_proof ≠ 0

def JacobianIdentityExists (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (I : Option (Fin g) → ThetaCharacteristic g M) (b : ThetaCharacteristic g M),
      thetaConstant M τ b ≠ 0 → (∃ z, thetaWronskianDet M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) (d e : ℕ),
        IsBihomogeneous A d e ∧ IsBihomogeneous B d e ∧ thetaJacobianIdentity M I b A B ∧
          ∃ z, eval (thetaConstantsAndValues M τ z) B ≠ 0 ∧ thetaWronskianDet M τ z I ≠ 0

def RationalJacobianIdentityExists (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (I : Option (Fin g) → ThetaCharacteristic g M) (b : ThetaCharacteristic g M),
      thetaConstant M τ b ≠ 0 → (∃ z, thetaWronskianDet M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ levelSquaredCyclotomicField M) ∧ (∀ m, B.coeff m ∈ levelSquaredCyclotomicField M) ∧
        IsBihomogeneous A d e ∧ IsBihomogeneous B d e ∧ thetaJacobianIdentity M I b A B ∧
          ∃ z, eval (thetaConstantsAndValues M τ z) B ≠ 0 ∧ thetaWronskianDet M τ z I ≠ 0

def ZeroLocusContained (g M : ℕ) : Prop :=
  ∀ x ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M),
    (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧
      eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0) →
    (∃ c : ThetaCharacteristic g M, x (Sum.inr c) ≠ 0) → x ∈ thetaPointImage g M

def LocalPreimageApprox (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), sourceSiegel τ →
    (∃ c, thetaSeries M τ z₀ c ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (thetaConstantsAndValues M τ z₀),
      ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), sourceSiegel τ' →
        scaledThetaConstantsAndValues M τ' z s r ∈ O →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), sourceSiegel τ'' ∧
          scaledThetaConstantsAndValues M τ'' z' s' r' = scaledThetaConstantsAndValues M τ' z s r ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def FrameNonvanishing (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∃ f : Frame g M, thetaFrameDeterminant M τ f ≠ 0

def JacobianNonvanishing2 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → ThetaCharacteristic g M, thetaWronskianDet M τ z I ≠ 0

def SiegelReducible (g : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, isMinkowskiReduced c (symplecticAction2 γ τ)

def SiegelReductionConstant (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ SiegelReducible g (c g)

def DenominatorBoundLevel (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → 0 < N g M ∧ integralWronskianEquation g M (N g M)

end ArithmeticCore.AbelianHeights2.FaltingsHeightBounds
