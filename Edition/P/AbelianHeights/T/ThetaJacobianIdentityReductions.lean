/- Reading edition
Defines bihomogeneous theta determinant identities and states reductions involving
cyclotomic coefficients, transformed theta quotients, transcendence bases, and almost
everywhere evaluation of differential forms.
-/

module
public import P.AbelianHeights.T.ThetaAutomorphismReductionStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def thetaConstantsAndValues (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ :=
  Sum.elim (thetaConstant M τ) fun c => thetaSeries M τ z c

def twistedThetaConstantsAndValues (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ) (z : Fin g → ℂ) :
    ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ :=
  Sum.elim (fun c => ε c * thetaConstant M τ (σ c)) fun c => ε c * thetaSeries M τ z (σ c)

def thetaConstantWeight (g M : ℕ) : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℕ :=
  Sum.elim (fun _ => 1) fun _ => 0

def thetaValueWeight (g M : ℕ) : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℕ :=
  Sum.elim (fun _ => 0) fun _ => 1

def IsBihomogeneous {R : Type} [CommSemiring R]
    (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) R) (d e : ℕ) : Prop :=
  P.IsWeightedHomogeneous (thetaConstantWeight g M) d ∧
    P.IsWeightedHomogeneous (thetaValueWeight g M) e

def thetaJacobianIdentity (M : ℕ) (I : Option (Fin g) → ThetaCharacteristic g M) (b : ThetaCharacteristic g M)
    (A B : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ z : Fin g → ℂ,
    eval (thetaConstantsAndValues M τ z) B * thetaWronskianDet M τ z I =
      (2 * Real.pi * Complex.I) ^ g * eval (thetaConstantsAndValues M τ z) A * thetaConstant M τ b ^ 2 *
        thetaSeries M τ z (I none) ^ (g + 1)

def specializeThetaConstants {L : Type} [Field L] (y : ThetaCharacteristic g M → L)
    (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) L) :
    MvPolynomial (ThetaCharacteristic g M) L :=
  aeval (Sum.elim (fun c => MvPolynomial.C (y c)) X) P

def complexThetaJacobianExistence : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (I : Option (Fin g) → ThetaCharacteristic g M) (b : ThetaCharacteristic g M),
      thetaConstant M τ b ≠ 0 → (∃ z, thetaWronskianDet M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) (d e : ℕ),
        IsBihomogeneous A d e ∧ IsBihomogeneous B d e ∧ thetaJacobianIdentity M I b A B ∧
          ∃ z, eval (thetaConstantsAndValues M τ z) B ≠ 0 ∧ thetaWronskianDet M τ z I ≠ 0

def thetaJacobianCoefficientDescent (g M : ℕ) : Prop :=
  0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (I : Option (Fin g) → ThetaCharacteristic g M) (b : ThetaCharacteristic g M)
      (A B : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) (d e : ℕ),
      IsBihomogeneous A d e → IsBihomogeneous B d e → thetaJacobianIdentity M I b A B →
      ∀ z, eval (thetaConstantsAndValues M τ z) B ≠ 0 → thetaWronskianDet M τ z I ≠ 0 →
      ∃ A' B' : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ,
        (∀ m, A'.coeff m ∈ levelSquaredCyclotomicField M) ∧ (∀ m, B'.coeff m ∈ levelSquaredCyclotomicField M) ∧
        IsBihomogeneous A' d e ∧ IsBihomogeneous B' d e ∧ thetaJacobianIdentity M I b A' B' ∧
          eval (thetaConstantsAndValues M τ z) B' ≠ 0

def cyclotomicThetaJacobianExistence : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (I : Option (Fin g) → ThetaCharacteristic g M) (b : ThetaCharacteristic g M),
      thetaConstant M τ b ≠ 0 → (∃ z, thetaWronskianDet M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ levelSquaredCyclotomicField M) ∧ (∀ m, B.coeff m ∈ levelSquaredCyclotomicField M) ∧
        IsBihomogeneous A d e ∧ IsBihomogeneous B d e ∧ thetaJacobianIdentity M I b A B ∧
          ∃ z, eval (thetaConstantsAndValues M τ z) B ≠ 0 ∧ thetaWronskianDet M τ z I ≠ 0

def cyclotomicThetaJacobianReduction : Prop :=
  complexThetaJacobianExistence → (∀ g M : ℕ, thetaJacobianCoefficientDescent g M) → cyclotomicThetaJacobianExistence

def thetaJacobianGaloisTransform (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k →
    ∀ σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M, (∀ c, σ c = scaleCharacteristic hM k c) →
    ∀ (I : Option (Fin g) → ThetaCharacteristic g M) (b : ThetaCharacteristic g M)
      (A B : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ),
      (∀ m, A.coeff m ∈ levelSquaredCyclotomicField M) → (∀ m, B.coeff m ∈ levelSquaredCyclotomicField M) →
      thetaJacobianIdentity M I b A B →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ' → ∀ z : Fin g → ℂ,
        eval (twistedThetaConstantsAndValues M τ' σ (galoisTwistPhase M k) z) (B.map (φ : ℂ →+* ℂ)) *
            ((∏ s, galoisTwistPhase M k (I s)) * thetaWronskianDet M τ' z (σ ∘ I)) =
          (2 * Real.pi * Complex.I) ^ g *
            eval (twistedThetaConstantsAndValues M τ' σ (galoisTwistPhase M k) z) (A.map (φ : ℂ →+* ℂ)) *
            (galoisTwistPhase M k b * thetaConstant M τ' (σ b)) ^ 2 *
            (galoisTwistPhase M k (I none) * thetaSeries M τ' z (σ (I none))) ^ (g + 1)

def quotientJacobianDeterminant : Prop :=
  ∀ (g : ℕ) (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ),
    (∀ s, DifferentiableAt ℂ (f s) z) → f none z ≠ 0 →
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => f (some j) w / f none w) z (Pi.single k 1)).det *
        f none z ^ (g + 1) =
      (Matrix.of fun s t : Option (Fin g) =>
        t.elim (f s z) fun k => fderiv ℂ (f s) z (Pi.single k 1)).det

def thetaQuotientEvalAndDerivAE : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ),
    sourceSiegel τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ ε →
    ∀ P Q : MvPolynomial (ThetaCharacteristic g M) L, ρ Q ≠ 0 →
      (∀ᵐ z, evalThetaPolynomial s τ' σ ε Q z ≠ 0) ∧
      (∀ᵐ z, evalFieldElement s τ' σ ε ρ (ρ P / ρ Q) z =
        evalThetaPolynomial s τ' σ ε P z / evalThetaPolynomial s τ' σ ε Q z) ∧
      ∀ᵐ z, fderiv ℂ (evalFieldElement s τ' σ ε ρ (ρ P / ρ Q)) z =
        fderiv ℂ (fun w => evalThetaPolynomial s τ' σ ε P w / evalThetaPolynomial s τ' σ ε Q w) z

def thetaQuotientEvalReduction : Prop := ThetaSeriesAnalyticity → analyticZeroSetNull → thetaQuotientEvalAndDerivAE

def positiveLevelThetaNonvanishing : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → sourceSiegel τ →
    ∀ c : ThetaCharacteristic g M, ∃ z, thetaSeries M τ z c ≠ 0

def differentialModelOfFiniteGeneration : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (S : Finset K),
    IntermediateField.adjoin L (S : Set K) = ⊤ → ∀ (x : Fin g → K) (f : K),
      IsTranscendenceBasis L x → f ≠ 0 →
        ∃ m : ImportedTopFormModel L K g, (∀ j, (m.coord j : K) = x j) ∧ (m.coeff : K) = f

def thetaRatiosTranscendenceBasis : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F), isThetaRealization L i τ M F ρ →
      ρ (X (zeroCharacteristic hM)) ≠ 0 →
      thetaRelationIdeal ℂ (RingHom.id ℂ) τ M ≤
        Ideal.map (MvPolynomial.map i) (thetaRelationIdeal L i τ M) →
      ∀ I : Option (Fin g) → ThetaCharacteristic g M, (∃ z, thetaWronskianDet M τ z I ≠ 0) →
        ∃ x : Fin g → thetaFunctionField hM ρ,
          (∀ j, (x j : F) = ρ (X (I (some j))) / ρ (X (I none))) ∧ IsTranscendenceBasis L x

def thetaRatioDifferentialModel : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : ThetaCharacteristic g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (b : ThetaCharacteristic g M)
    (A B : MvPolynomial (ThetaCharacteristic g M) L) (e : ℕ) (x : Fin g → thetaFunctionField hM ρ),
    A.IsHomogeneous e → B.IsHomogeneous e → ρ A ≠ 0 → ρ B ≠ 0 → y b ≠ 0 →
    ρ (X (zeroCharacteristic hM)) ≠ 0 → IsTranscendenceBasis L x →
    ∃ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g,
      (∀ j, (m.coord j : thetaFunctionField hM ρ) = x j) ∧
      ((m.coeff : thetaFunctionField hM ρ) : F) = ρ B / (ρ A * algebraMap L F (y b ^ 2))

def thetaRatioModelReduction : Prop := differentialModelOfFiniteGeneration → thetaRatioDifferentialModel

def thetaFormEvalConstantAE : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : ThetaCharacteristic g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (I : Option (Fin g) → ThetaCharacteristic g M)
    (b : ThetaCharacteristic g M) (A B : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) L)
    (d e : ℕ) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ) (κ : ℂ),
    IsBihomogeneous A d e → IsBihomogeneous B d e → y b ≠ 0 → κ ≠ 0 →
    ρ (specializeThetaConstants y A) ≠ 0 → ρ (X (I none)) ≠ 0 →
    (∀ j, ((m.coord j : thetaFunctionField hM ρ) : F) = ρ (X (I (some j))) / ρ (X (I none))) →
    ((m.coeff : thetaFunctionField hM ρ) : F) =
      ρ (specializeThetaConstants y B) / (ρ (specializeThetaConstants y A) * algebraMap L F (y b ^ 2)) →
    sourceSiegel τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ ε →
    (fun c => ε c * thetaConstant M τ' (σ c)) = κ • (s ∘ y) →
    (∀ z, eval (twistedThetaConstantsAndValues M τ' σ ε z) (B.map s) *
          ((∏ t, ε (I t)) * thetaWronskianDet M τ' z (σ ∘ I)) =
        (2 * Real.pi * Complex.I) ^ g * eval (twistedThetaConstantsAndValues M τ' σ ε z) (A.map s) *
          (ε b * thetaConstant M τ' (σ b)) ^ 2 *
          (ε (I none) * thetaSeries M τ' z (σ (I none))) ^ (g + 1)) →
    ∀ᵐ z, modelJacobianFunction hM m s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def thetaFormEvalReduction : Prop := thetaQuotientEvalAndDerivAE → quotientJacobianDeterminant → ThetaSeriesAnalyticity → thetaFormEvalConstantAE

def cyclotomicSubfieldInRange : Prop :=
  ∀ (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (ζ : L), i ζ = rootOfUnityLevelSq M 1 →
    ∀ x ∈ levelSquaredCyclotomicField M, x ∈ i.range

def thetaJacobianAssemblyReduction : Prop :=
  cyclotomicThetaJacobianExistence → (∀ (g M : ℕ) (hM : 0 < M), thetaJacobianGaloisTransform g M hM) →
    thetaRatioDifferentialModel → thetaFormEvalConstantAE → thetaRatiosTranscendenceBasis → ThetaIdealBaseChangeEventually →
    positiveLevelThetaNonvanishing → cyclotomicSubfieldInRange → CyclotomicEmbeddingCompatibility → EmbeddingExtendsToComplexAut →
    WronskianNonvanishingAtLevel → completeSystemMonomialNonzero → TwistPhaseBasicProperties →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ConjugateJacobianNormalization g M hM

end ArithmeticCore.AbelianHeights2
