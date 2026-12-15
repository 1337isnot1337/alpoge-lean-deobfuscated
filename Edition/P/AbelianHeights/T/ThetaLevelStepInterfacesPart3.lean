/- Reading edition
Defines level-dependent predicates for theta closure, Jacobian nonvanishing, decay,
symplectic congruence, torsion vanishing and theta transformation laws, explicit lcm-type
levels, and implication statements linking these steps.
-/

module
public import P.AbelianHeights.F.FaltingsHeightUpperBoundsPart2
public import P.AbelianHeights.C.CongruenceThetaTransformationAssembly
public import P.AbelianHeights.T.ThetaWronskianAndImageClosure
public import P.AbelianHeights.T.ThetaStructureRoadmapStatements
public import P.AbelianHeights.T.ThetaModulusRecoveryStatements
public import P.AbelianHeights.T.ThetaJacobianLocalInterfacesPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

open MvPolynomial Matrix

variable {g M : ℕ}

def ThetaClosureContained (g M : ℕ) : Prop :=
  ∀ x ∈ closure (thetaPointImage g M),
    (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧
      eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0) →
    (∃ c : ThetaCharacteristic g M, x (Sum.inr c) ≠ 0) → x ∈ thetaPointImage g M

def JacobianNonvanishingOnSiegel (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → ThetaCharacteristic g M, thetaWronskianDet M τ z I ≠ 0

def ThetaNullDecayAt (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
      (∃ c' : ThetaCharacteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
      (∀ c' : ThetaCharacteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
      ∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T →
        ‖eval (thetaConstantVector M τ) (characteristicMonomial T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def TorsionEquivExtends (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → sourceSiegel τ' →
    (∀ p q, ProjectivelyEqualThetaVectors 2 τ τ' (scaledPeriodVector τ M p q) (scaledPeriodVector τ' M p q)) →
      ∀ z, ∃ z', ProjectivelyEqualThetaVectors 2 τ τ' z z'

def ThetaEquivSymplecticCongruent (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → sourceSiegel τ' → ProjectivelyEqualThetaConstants M τ τ' →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      IsCongruentToIdentity (M * 2) γ ∧ τ' = siegelAction γ τ

def ThetaEquivExtendsPointwise (g M : ℕ) : Prop :=
  ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ₁ → sourceSiegel τ₂ → ProjectivelyEqualThetaConstants M τ₁ τ₂ →
    ∀ z, ∃ z', ProjectivelyEqualThetaVectors M τ₁ τ₂ z z'

def HomogeneousDegreeSeparates (k : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < k g ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ y : ThetaCharacteristic g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (ThetaCharacteristic g 2) ℂ, G.IsHomogeneous (k g) →
        (∀ z, eval (thetaVector 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • thetaVector 2 τ z

def TorsionVanishingLevel (m : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → 0 < m g N k ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (ThetaCharacteristic g N) ℂ), sourceSiegel τ →
      G.IsHomogeneous k →
      (∀ p q, eval (thetaVector N τ (scaledPeriodVector τ (m g N k) p q)) G = 0) →
        ∀ z, eval (thetaVector N τ z) G = 0

def ThetaTransformLevel (K : ℕ → ℕ → ℕ) : Prop :=
  ∀ g N : ℕ, 2 ≤ N → 0 < K g N ∧ ∀ M : ℕ, 0 < M → K g N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      IsCongruentToIdentity (M * N) γ → ∃ ε : ThetaCharacteristic g M → ℂ,
        (∀ c c', ThetaCharacteristicCongruent M N c c' → ε c = ε c') ∧
        ∀ τ, sourceSiegel τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, thetaSeries M (siegelAction γ τ) (A *ᵥ z) c = h z * ε c * thetaSeries M τ z c

def ZeroLocusContainedLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → ZeroLocusContained g M

def PointwiseEquivLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → ThetaEquivExtendsPointwise g M

def CombinedLevelProperty (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → ComplexAutThetaTransformation g M hM

def zeroLocusLevelBound (L B B' : ℕ → ℕ) (g : ℕ) : ℕ :=
  L g * (2 * max (B g) 1) * (4 * max (B' g) 1)

def equivLcmLevel (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ) (g : ℕ) : ℕ :=
  Nat.lcm (2 * m g 2 (k g)) (K g 2)

def combinedLevel2 (L L' : ℕ → ℕ) (g : ℕ) : ℕ :=
  2 * Nat.lcm 4 (Nat.lcm (L g) (L' g))

def ThetaTransformDoubleLevel : Prop :=
  ThetaTransformLevel fun _ N => 2 * N

def PointwiseEquivFromTransform : Prop :=
  ThetaTorsionProjectiveInvariance → EvenLevelThetaNonvanishing → ProjectiveEqualityIsAffine →
    thetaLevelTwoEquivTranslate → AffineTorsionGivesCongruenceSymplectic → CongruentCharacteristicNonvanishing →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ), HomogeneousDegreeSeparates k →
      TorsionVanishingLevel m → ThetaTransformLevel K →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → K g 2 ∣ M → ThetaEquivExtendsPointwise g M

def JacobianNonvanishingFromSiegel : Prop :=
  symplecticActionWellDefined2 → thetaFunctionTransformationLaw → PerturbedThetaSmoothness →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → SiegelReducible g c →
      (∀ M : ℕ, B ≤ M → JacobianNonvanishingOnSiegel g c M) →
      ∀ M : ℕ, 0 < M → 2 * max B 1 ∣ M → JacobianNonvanishing2 g M

def ThetaClosureFromDecay : Prop :=
  symplecticActionWellDefined2 → thetaFunctionTransformationLaw → PerturbedThetaSmoothness →
    levelTwoThetaNonvanishing →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → SiegelReducible g c →
      (∀ M : ℕ, B ≤ M → ThetaNullDecayAt g c M) →
      ∀ M : ℕ, 0 < M → 4 * max B 1 ∣ M → ThetaClosureContained g M

def ZeroLocusFromClosure : Prop :=
  ThetaVanishingIdealPrime → ThetaImageAlgebraicDependence → thetaConstantLocalSmoothness → PerturbedThetaSmoothness →
    PrimitivePresentationExists → DiscriminantNonvanishingDense → SeparableCoverConnected →
    ImmersionImageOpenInZeroLocus →
    ∀ g M : ℕ, 0 < M → FrameNonvanishing g M → JacobianNonvanishing2 g M →
      ThetaClosureContained g M → ZeroLocusContained g M

def ConjugacyCriterion : Prop :=
  completeSystemMonomialNonzero → ScalingPreservesCompleteSystems → EvenLevelThetaNonvanishing → TwistPhaseBasicProperties →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → ZeroLocusContained g M → ThetaEquivExtendsPointwise g M →
      AutThetaPointIdealVanishing g M hM → ProjectiveAutThetaTransformation g M hM

def ZeroLocusLevelRepresentation : Prop :=
  JacobianNonvanishingFromSiegel → ThetaClosureFromDecay → ZeroLocusFromClosure →
  ThetaImageAlgebraicDependence →
    ∀ (L B B' : ℕ → ℕ) (c : ℕ → ℝ),
      (∀ g, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → FrameNonvanishing g M) →
      SiegelReductionConstant c →
      (∀ g M : ℕ, B g ≤ M → JacobianNonvanishingOnSiegel g (c g) M) →
      (∀ g M : ℕ, B' g ≤ M → ThetaNullDecayAt g (c g) M) →
      ZeroLocusContainedLevel (zeroLocusLevelBound L B B')

def ConjugacyLevelAgreement : Prop :=
  ConjugacyCriterion → ThetaRelationIdealPrime → ThetaQuotientTranscendenceDegree → EvenLevelThetaNonvanishing →
    ∀ L L' : ℕ → ℕ, ZeroLocusContainedLevel L → PointwiseEquivLevel L' →
      CombinedLevelProperty (combinedLevel2 L L')

end ArithmeticCore.AbelianHeights2.FaltingsHeightBounds
