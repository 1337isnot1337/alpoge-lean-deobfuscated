/- Reading edition
Defines a normalized Jacobian on scaled theta coordinates and formulates descent,
continuity, rational representation, and denominator clearing conditions for complex theta
Jacobian existence.
-/

module
public import P.AbelianHeights.T.ThetaJacobianIdentityReductions
public import P.AbelianHeights.T.ThetaWronskianRelationStatements
public import P.AbelianHeights.P.PresentationConnectivityStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

def scaledThetaConstantsAndValues (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ :=
  Sum.elim (s • thetaConstantVector M τ) (t • fun c => thetaSeries M τ z c)

open Classical in
def descendedNormalizedThetaJacobian (M : ℕ) (I : Option (Fin g) → ThetaCharacteristic g M)
    (x : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ) : ℂ :=
  if h : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      sourceSiegel p.1 ∧ x = scaledThetaConstantsAndValues M p.1 p.2.1 p.2.2.1 p.2.2.2 then
    h.choose.2.2.1 ^ 2 * h.choose.2.2.2 ^ (g + 1) *
      (thetaWronskianDet M h.choose.1 h.choose.2.1 I / (2 * Real.pi * Complex.I) ^ g)
  else 0

def thetaJacobianLocus (g M : ℕ) : Set (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ) :=
  {x | x ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M) ∧
    (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧
      eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0) ∧ ∃ c, x (Sum.inr c) ≠ 0}

def scaledThetaJacobianWellDefined : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (I : Option (Fin g) → ThetaCharacteristic g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), sourceSiegel τ₁ → sourceSiegel τ₂ →
      scaledThetaConstantsAndValues M τ₁ z₁ s₁ t₁ = scaledThetaConstantsAndValues M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * thetaWronskianDet M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * thetaWronskianDet M τ₂ z₂ I

def descendedThetaJacobianContinuity : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ I : Option (Fin g) → ThetaCharacteristic g M,
      ContinuousOn (descendedNormalizedThetaJacobian M I) (thetaJacobianLocus g M)

def thetaJacobianLocalPresentations : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), sourceSiegel τ →
      (∃ c, thetaSeries M τ z₀ c ≠ 0) →
      ∃ (d : ℕ) (𝒢 : PrimitiveElementPresentation (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) d)
        (h : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ),
        𝒢.IsGenericProjection (thetaImageVanishingIdeal g M) h ∧
        (∀ x ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M), eval x h ≠ 0 → x ∈ thetaJacobianLocus g M) ∧
        eval (𝒢.coordProjection2 (thetaConstantsAndValues M τ z₀)) 𝒢.additional_joint_input_proof ≠ 0

def continuousIntegralRootIsRational : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PrimitiveElementPresentation ι d), P.IsPrime → 𝒢.IsGenericProjection P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) →
      ContinuousOn w {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0} →
      ∃ A B : MvPolynomial ι ℂ, B ∉ P ∧ ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 →
        eval x B * w x = eval x A

def clearIntegralRootDenominator : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PrimitiveElementPresentation ι d), P.IsPrime → 𝒢.IsGenericProjection P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ) (A B : MvPolynomial ι ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) → B ∉ P →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 → eval x B * w x = eval x A) →
      ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 →
        eval x B ≠ 0 → eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ^ k * w x = eval x A'

def presentationNonzeroLocusDense : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PrimitiveElementPresentation ι d) (B : MvPolynomial ι ℂ), P.IsPrime → 𝒢.IsGenericProjection P h → B ∉ P →
      zeroLocus ℂ P ⊆ closure {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 ∧ eval x B ≠ 0}

def thetaVanishingIdealPrime : Prop :=
  ∀ g M : ℕ, 0 < M → (thetaImageVanishingIdeal g M).IsPrime

def thetaJacobianExistenceFromDescent : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → rationalWronskianRelation g M) →
    scaledThetaJacobianWellDefined → descendedThetaJacobianContinuity → thetaJacobianLocalPresentations →
    continuousIntegralRootIsRational → clearIntegralRootDenominator → thetaVanishingIdealPrime → positiveLevelThetaNonvanishing →
    ThetaSeriesAnalyticity → presentationNonzeroLocusDense → completeSystemMonomialNonzero → complexThetaJacobianExistence

end ArithmeticCore.AbelianHeights2
