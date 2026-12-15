/- Reading edition
Defines Fourier coefficients for polynomials in theta constants, values and normalized
derivatives, and formulates expansion and arithmetic criteria for Galois preservation of
polynomial relations.
-/

module
public import P.AbelianHeights.T.ThetaJacobianIdentityReductions
public import P.AbelianHeights.T.ThetaPolynomialExponentialExpansion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

abbrev ThetaDerivativeIndex (g M : ℕ) : Type :=
  (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ⊕ (ThetaCharacteristic g M × Fin g)

def normalizedThetaDerivative2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : ThetaCharacteristic g M) (j : Fin g) : ℂ :=
  fderiv ℂ (fun w => thetaSeries M τ w c) z (Pi.single j 1) / (2 * Real.pi * Complex.I)

def thetaValuesAndDerivatives (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    ThetaDerivativeIndex g M → ℂ :=
  Sum.elim (thetaConstantsAndValues M τ z) fun p => normalizedThetaDerivative2 M τ z p.1 p.2

def twistedThetaValuesAndDerivatives (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ) (z : Fin g → ℂ) :
    ThetaDerivativeIndex g M → ℂ :=
  Sum.elim (twistedThetaConstantsAndValues M τ σ ε z) fun p => ε p.1 * normalizedThetaDerivative2 M τ z (σ p.1) p.2

def thetaDerivativeGaloisTransform (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k →
    ∀ σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M, (∀ c, σ c = scaleCharacteristic hM k c) →
    ∀ Q : MvPolynomial (ThetaDerivativeIndex g M) ℂ,
      (∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ z, eval (thetaValuesAndDerivatives M τ z) Q = 0) →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ' → ∀ z : Fin g → ℂ,
        eval (twistedThetaValuesAndDerivatives M τ' σ (galoisTwistPhase M k) z) (Q.map (φ : ℂ →+* ℂ)) = 0

def jacobianTransformOfDerivativeTransform : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), thetaDerivativeGaloisTransform g M hM → thetaJacobianGaloisTransform g M hM

def thetaIndexCharacteristic : ThetaDerivativeIndex g M → ThetaCharacteristic g M :=
  Sum.elim (Sum.elim id id) Prod.fst

def thetaIndexUsesVariable : ThetaDerivativeIndex g M → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun _ => true) fun _ => true

abbrev ThetaMonomialSlot (m : ThetaDerivativeIndex g M →₀ ℕ) : Type :=
  Σ x : ThetaDerivativeIndex g M, Fin (m x)

def shiftedSlotFrequency {m : ThetaDerivativeIndex g M →₀ ℕ} (n : ThetaMonomialSlot m → Fin g → ℤ) (s : ThetaMonomialSlot m) :
    Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((thetaIndexCharacteristic s.1).1 j : ℕ) : ℚ) / M

def monomialQuadraticFrequency {m : ThetaDerivativeIndex g M →₀ ℕ} (n : ThetaMonomialSlot m → Fin g → ℤ) :
    Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => shiftedSlotFrequency n s j * shiftedSlotFrequency n s k

def monomialLinearFrequency {m : ThetaDerivativeIndex g M →₀ ℕ} (n : ThetaMonomialSlot m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if thetaIndexUsesVariable s.1 then shiftedSlotFrequency n s else 0

def monomialDerivativeWeight {m : ThetaDerivativeIndex g M →₀ ℕ} (n : ThetaMonomialSlot m → Fin g → ℤ) : ℚ :=
  ∏ s, Sum.elim (fun _ => (1 : ℚ)) (fun p : ThetaCharacteristic g M × Fin g => shiftedSlotFrequency n s p.2) s.1

def monomialCharacteristicPhase {m : ThetaDerivativeIndex g M →₀ ℕ} (n : ThetaMonomialSlot m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, shiftedSlotFrequency n s j * (((thetaIndexCharacteristic s.1).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def thetaMonomialFourierCoeff (m : ThetaDerivativeIndex g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : ThetaMonomialSlot m → Fin g → ℤ // monomialQuadraticFrequency n = A ∧ monomialLinearFrequency n = v},
    (monomialDerivativeWeight n.1 : ℂ) * monomialCharacteristicPhase n.1

def thetaPolynomialFourierCoeff (Q : MvPolynomial (ThetaDerivativeIndex g M) ℂ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ Q.support, Q.coeff m * thetaMonomialFourierCoeff m A v

def thetaDerivativeFourierExpansion (g M : ℕ) : Prop :=
  0 < M → ∀ (Q : MvPolynomial (ThetaDerivativeIndex g M) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), sourceSiegel τ →
    Summable (fun shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖thetaPolynomialFourierCoeff Q shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z‖) ∧
      HasSum (fun shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          thetaPolynomialFourierCoeff Q shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z)
        (eval (thetaValuesAndDerivatives M τ z) Q)

def thetaMonomialCoeffArithmetic (g M : ℕ) : Prop :=
  0 < M → ∀ (m : ThetaDerivativeIndex g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
    thetaMonomialFourierCoeff m A v ∈ levelSquaredCyclotomicField M ∧
      (thetaMonomialFourierCoeff m A v ≠ 0 → A.IsSymm ∧
        (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧ ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def twistedThetaDerivativeExpansion (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k →
    ∀ σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M, (∀ c, σ c = scaleCharacteristic hM k c) →
    ∀ (Q : MvPolynomial (ThetaDerivativeIndex g M) ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ), sourceSiegel τ' →
      HasSum (fun shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          φ (thetaPolynomialFourierCoeff Q shiftPair3.1 shiftPair3.2) * expCharacter shiftPair3.1 shiftPair3.2 τ' z)
        (eval (twistedThetaValuesAndDerivatives M τ' σ (galoisTwistPhase M k) z) (Q.map (φ : ℂ →+* ℂ)))

def derivativeGaloisOfFourierCriteria : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), thetaDerivativeFourierExpansion g M → thetaMonomialCoeffArithmetic g M →
    exp_series_coeffs_unique g → twistedThetaDerivativeExpansion g M hM → thetaDerivativeGaloisTransform g M hM

end ArithmeticCore.AbelianHeights2
