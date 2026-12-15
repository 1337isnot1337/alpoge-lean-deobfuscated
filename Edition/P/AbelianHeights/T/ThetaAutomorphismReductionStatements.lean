/- Reading edition
Defines cyclotomic coefficient conditions, twisted theta coordinates and reduction
statements connecting vanishing ideal invariance to transformation laws under complex
field automorphisms.
-/

module
public import P.AbelianHeights.G.GaloisConjugationOfThetaConstants
public import P.AbelianHeights.T.ThetaWronskianAndImageClosure
public import P.AbelianHeights.T.ThetaProductSurjectivityStatements
public import P.AbelianHeights.T.ThetaFunctionFieldDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

def levelSquaredCyclotomicField (M : ℕ) : Subfield ℂ :=
  Subfield.closure {rootOfUnityLevelSq M 1}

def twistedThetaSubstitution (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ) :
    MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ →ₐ[ℂ]
      MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ :=
  aeval (Sum.elim (fun c => MvPolynomial.C (ε c) * X (Sum.inl (σ c)))
    (fun c => MvPolynomial.C (ε c) * X (Sum.inr (σ c))))

def untwistedAutThetaPoint (φ : ℂ ≃+* ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ :=
  Sum.elim (fun c => φ (thetaConstant M τ (σ.symm c)) / ε (σ.symm c))
    (fun c => φ (thetaSeries M τ z (σ.symm c)) / ε (σ.symm c))

def ThetaIdealCyclotomicSpan (g M : ℕ) : Prop :=
  0 < M → ∀ P ∈ thetaImageVanishingIdeal g M,
    P ∈ Submodule.span ℂ {Q : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ |
      Q ∈ thetaImageVanishingIdeal g M ∧ ∀ m, Q.coeff m ∈ levelSquaredCyclotomicField M}

def ThetaIdealTwistInvariance (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k →
    ∀ σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M, (∀ c, σ c = scaleCharacteristic hM k c) →
    ∀ P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ,
      (∀ m, P.coeff m ∈ levelSquaredCyclotomicField M) →
      (P ∈ thetaImageVanishingIdeal g M ↔
        twistedThetaSubstitution σ (galoisTwistPhase M k) (P.map (φ : ℂ →+* ℂ)) ∈ thetaImageVanishingIdeal g M)

def CyclotomicEndomorphismAndPhaseClosure : Prop :=
  ∀ (g M : ℕ), 0 < M →
    (∀ (ψ : ℂ →+* ℂ) (x : ℂ), x ∈ levelSquaredCyclotomicField M → ψ x ∈ levelSquaredCyclotomicField M) ∧
      ∀ (k : ℕ) (c : ThetaCharacteristic g M), galoisTwistPhase M k c ∈ levelSquaredCyclotomicField M

def AutThetaPointIdealVanishing (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k →
    ∀ σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M, (∀ c, σ c = scaleCharacteristic hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ z : Fin g → ℂ,
      ∀ P ∈ thetaImageVanishingIdeal g M, eval (untwistedAutThetaPoint φ σ (galoisTwistPhase M k) τ z) P = 0

def IdealTwistToPointVanishing : Prop :=
  CyclotomicEndomorphismAndPhaseClosure → ∀ (g M : ℕ) (hM : 0 < M), ThetaIdealCyclotomicSpan g M →
    ThetaIdealTwistInvariance g M hM → AutThetaPointIdealVanishing g M hM

def ScalingPreservesCompleteSystems : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), 4 ∣ M → Nat.Coprime k M →
    ∀ σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M, (∀ c, σ c = scaleCharacteristic hM k c) →
    ∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T → isCompleteCharacteristicSystem M (T.map σ.toEmbedding)

def ThetaConstantsDetermineVectorImage : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ₁ → sourceSiegel τ₂ → ProjectivelyEqualThetaConstants M τ₁ τ₂ →
      ∀ z, ∃ z', ProjectivelyEqualThetaVectors M τ₁ τ₂ z z'

def ProjectiveAutThetaTransformation (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k →
    ∀ σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M, (∀ c, σ c = scaleCharacteristic hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), sourceSiegel τ' ∧
        (fun c => galoisTwistPhase M k c * thetaConstant M τ' (σ c)) = κ • (φ ∘ thetaConstant M τ) ∧
        ∀ z : Fin g → ℂ, ∃ (r : ℂ) (z' : Fin g → ℂ),
          (fun c => φ (thetaSeries M τ z c)) =
            r • fun c => galoisTwistPhase M k c * thetaSeries M τ' z' (σ c)

def VanishingToProjectiveTransformation : Prop :=
  ZariskiClosureCharacteristicRecovery → completeSystemMonomialNonzero → ScalingPreservesCompleteSystems → ThetaNonvanishing2 →
    ThetaConstantsDetermineVectorImage → TwistPhaseBasicProperties →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      AutThetaPointIdealVanishing g M hM → ProjectiveAutThetaTransformation g M hM

def ThetaVanishingStableUnderScaling : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ), 1 ≤ g → 0 < M → sourceSiegel τ →
    ∀ P : MvPolynomial (ThetaCharacteristic g M) ℂ,
      (∀ z, eval (fun c => ε c * thetaSeries M τ z (σ c)) P = 0) →
      ∀ (t : ℂ) (z : Fin g → ℂ), eval (t • fun c => ε c * thetaSeries M τ z (σ c)) P = 0

def AlgIndepUnderCoeffAutomorphism : Prop :=
  ∀ (ι : Type) [Fintype ι] (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) (n : ℕ),
    (∃ v : Fin n → MvPolynomial ι ℂ ⧸ I, AlgebraicIndependent ℂ v) →
      ∃ v : Fin n → MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I,
        AlgebraicIndependent ℂ v

def GenusZeroAutThetaTransformation : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), ComplexAutThetaTransformation 0 M hM

def ProjectiveToAutThetaTransformation : Prop :=
  ThetaVanishingStableUnderScaling → ThetaRelationIdealPrime → ThetaQuotientTranscendenceDegree → PrimeEqualityByDimension →
    AlgIndepUnderCoeffAutomorphism → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      ProjectiveAutThetaTransformation g M hM → ComplexAutThetaTransformation g M hM

def AutThetaTransformationOnMultiples : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ComplexAutThetaTransformation g M hM

end ArithmeticCore.AbelianHeights2
