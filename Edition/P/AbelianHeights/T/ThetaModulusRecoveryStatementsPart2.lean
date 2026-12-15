/- Reading edition
Defines propositions and reduction implications showing that projectively equal theta
constants or torsion values determine the period matrix up to a congruence symplectic
transformation, plus related nonvanishing and Wronskian statements.
-/

module
public import P.AbelianHeights.T.ThetaInputsMainAssemblyPart2
public import P.AbelianHeights.T.ThetaProportionalityLatticeTranslates
public import P.AbelianHeights.T.ThetaTransformationHypotheses

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix MvPolynomial Complex

def LevelTwoThetaImageCharacterized : Prop :=
  ∀ g : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ y : ThetaCharacteristic g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (ThetaCharacteristic g 2) ℂ, G.IsHomogeneous k →
        (∀ z, eval (thetaVector 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • thetaVector 2 τ z

def TorsionAgreementExtendsToAllPoints : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → sourceSiegel τ' →
      (∀ p q, ProjectivelyEqualThetaVectors 2 τ τ' (scaledPeriodVector τ M p q) (scaledPeriodVector τ' M p q)) →
        ∀ z, ∃ z', ProjectivelyEqualThetaVectors 2 τ τ' z z'

def TorsionAgreementReduction : Prop :=
  EvenLevelThetaTorsionSampling → EvenLevelThetaNonvanishing → LevelTwoThetaImageCharacterized → TorsionAgreementExtendsToAllPoints

def ProjectiveEqualityIsAffine : Prop :=
  ∀ (g : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ → sourceSiegel τ' →
    (∀ z, ∃ z', ProjectivelyEqualThetaVectors 2 τ τ' z z') →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, ProjectivelyEqualThetaVectors 2 τ τ' z (R *ᵥ z + b)

def AffineThetaMultiplierExpQuadratic : Prop :=
  ∀ (g : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), sourceSiegel τ → sourceSiegel τ' →
    (∀ z, ProjectivelyEqualThetaVectors 2 τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        thetaVector 2 τ' (R *ᵥ z + b) =
          Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • thetaVector 2 τ z

def AffineThetaMultiplierReduction : Prop :=
  thetaFunctionDifferentiable → EvenLevelThetaNonvanishing → thetaLevelTwoEquivTranslate →
    ThetaTranslationFormula → quasiperiodicUnitIsExpQuadratic → AffineThetaMultiplierExpQuadratic

def AffineTorsionGivesCongruenceSymplectic : Prop :=
  ∀ (g M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 0 < M → 2 ∣ M → sourceSiegel τ → sourceSiegel τ' →
    (∀ z, ProjectivelyEqualThetaVectors 2 τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ scaledPeriodVector τ M p q + b = scaledPeriodVector τ' M p q + ((2 : ℕ) : ℂ) • periodVector2 τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      IsCongruentToIdentity (M * 2) γ ∧ τ' = siegelAction γ τ

def CongruenceSymplecticReduction : Prop :=
  ThetaTranslationFormula → EvenLevelThetaNonvanishing → AffineThetaMultiplierExpQuadratic →
    AffineTorsionGivesCongruenceSymplectic

def CongruentCharacteristicNonvanishing : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M), 0 < M → 2 ∣ M →
    sourceSiegel τ → ∃ c', ThetaCharacteristicCongruent M 2 c c' ∧ thetaConstant M τ c' ≠ 0

def CongruentNonvanishingReduction : Prop :=
  EvenLevelThetaNonvanishing → CongruentCharacteristicNonvanishing

def ThetaConstantsDetermineModulus : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → sourceSiegel τ' → ProjectivelyEqualThetaConstants M τ τ' →
      ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
        IsCongruentToIdentity (M * 2) γ ∧ τ' = siegelAction γ τ

def ThetaConstantsModulusReduction : Prop :=
  ThetaTorsionProjectiveInvariance → TorsionAgreementExtendsToAllPoints → ProjectiveEqualityIsAffine →
    thetaLevelTwoEquivTranslate → AffineTorsionGivesCongruenceSymplectic → ThetaConstantsDetermineModulus

def ThetaVectorImageReduction : Prop :=
  ThetaConstantsDetermineModulus → CongruenceThetaTransformation → CongruentCharacteristicNonvanishing →
    ThetaConstantsDetermineVectorImage

def ScaledJacobianReduction : Prop :=
  ThetaConstantsDetermineModulus → CongruenceThetaTransformation → CongruentCharacteristicNonvanishing →
    EvenLevelThetaNonvanishing → thetaEvenLevelEquivTranslate → thetaMultiplierDetIdentity →
      scaledThetaJacobianWellDefined

def LocalApproximationReduction : Prop :=
  ThetaConstantsDetermineModulus → thetaEvenLevelEquivTranslate → thetaTransformationFormula →
    CongruentCharacteristicNonvanishing → scaledThetaLocalApproximation

def TransformMatrixReduction : Prop :=
  thetaEvenLevelEquivTranslate → EvenLevelThetaNonvanishing → thetaTransformMatrixDetermined

def AutThetaTransformationReduction : Prop :=
  ZariskiClosureCharacteristicRecovery → completeSystemMonomialNonzero → ScalingPreservesCompleteSystems → EvenLevelThetaNonvanishing →
    ThetaConstantsDetermineVectorImage → TwistPhaseBasicProperties →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      AutThetaPointIdealVanishing g M hM → ProjectiveAutThetaTransformation g M hM

def EventuallyRationalWronskianRelation : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → rationalWronskianRelation g M

end ArithmeticCore.AbelianHeights2
