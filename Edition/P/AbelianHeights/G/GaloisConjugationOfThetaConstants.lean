/- Reading edition
Defines roots of unity of order M², the scaling of theta characteristics by k coprime to
M, and the twisting phases, then packages hypotheses showing how field embeddings
conjugate theta constant realizations.
-/

module
public import P.AbelianHeights.T.ThetaModelArchimedeanAndLocalInputs

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField

variable {g M : ℕ}

def rootOfUnityLevelSq (M k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))

def scaleCharacteristic (hM : 0 < M) (k : ℕ) (c : ThetaCharacteristic g M) : ThetaCharacteristic g M :=
  (c.1, fun j => ⟨k * (c.2 j : ℕ) % M, Nat.mod_lt _ hM⟩)

def galoisTwistPhase (M k : ℕ) (c : ThetaCharacteristic g M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M)

def GaloisConjugateThetaRealization (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ →
        ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
          (∀ ζ : L, i ζ = rootOfUnityLevelSq M 1 → s ζ = rootOfUnityLevelSq M k) →
          ∀ σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M, (∀ c, σ c = scaleCharacteristic hM k c) →
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), sourceSiegel τ' ∧
            RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ (galoisTwistPhase M k) ∧
            (fun c => galoisTwistPhase M k c * thetaConstant M τ' (σ c)) = κ • (s ∘ y)

def ConjugateJacobianNormalization (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ →
        ∃ m₀ : ImportedTopFormModel L (thetaFunctionField hM ρ) g,
          ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
            (∀ ζ : L, i ζ = rootOfUnityLevelSq M 1 → s ζ = rootOfUnityLevelSq M k) →
            ∀ σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M, (∀ c, σ c = scaleCharacteristic hM k c) →
            ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), sourceSiegel τ' →
              RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ (galoisTwistPhase M k) →
              (fun c => galoisTwistPhase M k c * thetaConstant M τ' (σ c)) = κ • (s ∘ y) →
              ∀ᵐ z, modelJacobianFunction hM m₀ s τ' σ (galoisTwistPhase M k) z =
                κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def ScaledIntegralRefForm (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L) (κ : ℂ),
      thetaConstant M τ = κ • (i ∘ y) → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m₀ : ImportedTopFormModel L (thetaFunctionField hM ρ) g,
          (∀ᵐ z, modelJacobianFunction hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          refFormScaledIntegral hM ρ y m₀ N₁

def ConjugationStepsHyp : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    GaloisConjugateThetaRealization g M hM ∧ ConjugateJacobianNormalization g M hM ∧ ScaledIntegralRefForm g M hM N₁

def NormalizedRefAfterQuarticExtExists : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    normalizedRefAfterQuarticExt g M hM N₁

def CyclotomicEmbeddingCompatibility : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ (L : Type) [Field L] (i s : L →+* ℂ),
    (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    (∃ ζ : L, i ζ = rootOfUnityLevelSq M 1) ∧
      ∃ k : ℕ, Nat.Coprime k M ∧ ∀ ζ : L, i ζ = rootOfUnityLevelSq M 1 → s ζ = rootOfUnityLevelSq M k

def CharacteristicScalingIsPerm : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), Nat.Coprime k M →
    ∃ σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M, ∀ c, σ c = scaleCharacteristic hM k c

def TwistPhaseBasicProperties : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ),
    (∀ c : ThetaCharacteristic g M, ‖galoisTwistPhase M k c‖ = 1) ∧
      (∀ c : ThetaCharacteristic g M, scaleCharacteristic hM 1 c = c) ∧
      (∀ c : ThetaCharacteristic g M, galoisTwistPhase M 1 c = 1)

def TrivialTwistRelationIdeal : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
    thetaRelationIdeal2 L i τ M (Equiv.refl _) (fun _ => 1) = thetaRelationIdeal L i τ M

def ConjugationStepsImplyNormalizedRef : Prop :=
  CyclotomicEmbeddingCompatibility → CharacteristicScalingIsPerm → TwistPhaseBasicProperties → TrivialTwistRelationIdeal →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), GaloisConjugateThetaRealization g M hM → ConjugateJacobianNormalization g M hM →
      ScaledIntegralRefForm g M hM N₁ → normalizedRefAfterQuarticExt g M hM N₁

def EmbeddingExtendsToComplexAut : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i s : L →+* ℂ), ∃ φ : ℂ ≃+* ℂ, ∀ a, φ (i a) = s a

def ComplexAutThetaTransformation (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k →
    ∀ σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M, (∀ c, σ c = scaleCharacteristic hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), sourceSiegel τ' ∧
        (fun c => galoisTwistPhase M k c * thetaConstant M τ' (σ c)) = κ • (φ ∘ thetaConstant M τ) ∧
        ∀ P : MvPolynomial (ThetaCharacteristic g M) ℂ,
          (∀ z, eval (fun c => thetaSeries M τ z c) P = 0) ↔
            ∀ z, eval (fun c => galoisTwistPhase M k c * thetaSeries M τ' z (σ c))
              (P.map (φ : ℂ →+* ℂ)) = 0

def AutTransformationImpliesConjugateRealization : Prop :=
  CyclotomicEmbeddingCompatibility → EmbeddingExtendsToComplexAut →
    ∀ (g M : ℕ) (hM : 0 < M), ComplexAutThetaTransformation g M hM → GaloisConjugateThetaRealization g M hM

end ArithmeticCore.AbelianHeights2
