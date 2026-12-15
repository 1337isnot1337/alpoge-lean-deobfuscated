/- Reading edition
States the framework for theta constants and frame coordinates on Siegel space, including
Fourier expansions with algebraic coefficients, dimension bounds, generic theta points,
and primality and integrality of the rational relation ideal.
-/

module
public import P.AbelianHeights.T.ThetaTransformationLawStatements
public import P.AbelianHeights.A.AnalyticIntegralityCriteria
public import P.AbelianHeights.T.ThetaStructureRoadmapStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial Filter Topology

def AlgebraicFourierExpansionExists : Prop :=
  ∀ g M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧
    ∃ Φ : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ →ₗ[ℂ] ((SymmetricIndex g → ℤ) → ℂ),
      (∀ G T, Φ G T ≠ 0 → ∀ x : Fin g → ℝ, 0 ≤ ∑ p : SymmetricIndex g, (T p : ℝ) * x p.1.1 * x p.1.2) ∧
      (∀ G (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
        HasSum (fun T : SymmetricIndex g → ℤ =>
            Φ G T * exp (2 * Real.pi * I * (∑ p : SymmetricIndex g, (T p : ℂ) * τ p.1.1 p.1.2) / L))
          (aeval (thetaFrameCoordinates M τ) G)) ∧
      (∀ m T, IsAlgebraic ℚ (Φ (monomial m 1) T)) ∧
      ∀ G, (∀ τ, sourceSiegel τ → aeval (thetaFrameCoordinates M τ) G = 0) → Φ G = 0

def RelationsSpannedByAlgebraic : Prop :=
  ∀ g M : ℕ, 0 < M → ∀ G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ,
    (∀ τ, sourceSiegel τ → aeval (thetaFrameCoordinates M τ) G = 0) →
      G ∈ Submodule.span ℂ {G' | (∀ τ, sourceSiegel τ → aeval (thetaFrameCoordinates M τ) G' = 0) ∧
        ∀ m, IsAlgebraic ℚ (G'.coeff m)}

def WeightedDimensionBound : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    ∀ s : Finset (MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (thetaFrameWeight g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} =>
        aeval (thetaFrameCoordinates M τ.1) G.1) →
      (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def GenericPointsAreThetaValues : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ h : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ,
      (∃ τ, sourceSiegel τ ∧ eval (thetaFrameCoordinates M τ) h ≠ 0) ∧
      ∀ x : ThetaCharacteristic g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ,
          (∀ τ, sourceSiegel τ → eval (thetaFrameCoordinates M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, sourceSiegel τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * thetaConstant M τ c)
            (fun f => s ^ thetaFrameExponent g * thetaFrameDeterminant M τ f)

namespace ThetaCoordinateModel

variable {g M : ℕ} {ε : Type}

def rationalRelationIdeal {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ}) => F s τ.1)

def extendedThetaCoords (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    ThetaCharacteristic g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => thetaConstant M τ c) (Sum.elim (fun f τ => thetaFrameDeterminant M τ f) E)

def extendedWeights2 (g M : ℕ) (extraWeight2 : ε → ℕ) : ThetaCharacteristic g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => thetaFrameExponent g) extraWeight2)

abbrev thetaRelationIdeal (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (ThetaCharacteristic g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  rationalRelationIdeal (extendedThetaCoords M E)

abbrev thetaCoordinateRing (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (ThetaCharacteristic g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ thetaRelationIdeal M E

def IsNormalThetaModel (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (extraWeight2 : ε → ℕ) : Prop :=
  ∃ _ : (thetaRelationIdeal M E).IsPrime,
    (∀ P ∈ thetaRelationIdeal M E, ∀ m,
      weightedHomogeneousComponent (extendedWeights2 g M extraWeight2) m P ∈ thetaRelationIdeal M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ thetaRelationIdeal M E) ∧
    (∀ s, ContinuousOn (extendedThetaCoords M E s) {τ | sourceSiegel τ}) ∧
    (∀ Q ∉ thetaRelationIdeal M E, ∀ τ, sourceSiegel τ →
      τ ∈ closure {τ' | sourceSiegel τ' ∧ aeval (fun s => extendedThetaCoords M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (ThetaCharacteristic g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ thetaRelationIdeal M E →
      IsIntegral (thetaCoordinateRing M E)
        (algebraMap (thetaCoordinateRing M E) (FractionRing (thetaCoordinateRing M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (thetaCoordinateRing M E) (FractionRing (thetaCoordinateRing M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | sourceSiegel τ} ∧ ∀ τ, sourceSiegel τ →
        aeval (fun s => extendedThetaCoords M E s τ) Q * v τ =
          aeval (fun s => extendedThetaCoords M E s τ) P

def FrameIntegralOverThetaConstants : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (thetaFrameExponent g * (q.natDegree - i))) ∧
      ∀ τ, sourceSiegel τ →
        (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (thetaFrameDeterminant M τ f) = 0

def ThetaModelHoldsAtLargeLevel : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    IsNormalThetaModel g M (ε := Empty) Empty.elim Empty.elim

end ThetaCoordinateModel

open ThetaCoordinateModel

def AlgebraicRelationsFromFourier : Prop := AlgebraicFourierExpansionExists → RelationsSpannedByAlgebraic

def DimensionBoundFromFourier : Prop :=
  AlgebraicFourierExpansionExists → thetaFrameTransformation → symplecticActionWellDefined2 → siegelReductionExists →
    PolynomialThetaTailBound → thetaWeightedSeriesIdentities → WeightedDimensionBound

def DimensionBoundConsequence : Prop := WeightedDimensionBound → thetaAlgebraicDependence

def FrameIntegralityAssembly : Prop :=
  frameThetaConstantBound → GenericPointsAreThetaValues → polyBoundImpliesIntegral → weightedComponentsVanish → RelationsSpannedByAlgebraic →
    siegelIdentityPrinciple → thetaAndFrameLineRegularity → polynomialLineRegularity → FrameIntegralOverThetaConstants

def ThetaModelAssembly2 : Prop :=
  FrameIntegralOverThetaConstants → weightedComponentsVanish → siegelIdentityPrinciple → thetaAndFrameLineRegularity →
    polynomialLineRegularity → integralQuotientContinuousExtension → ThetaModelHoldsAtLargeLevel

end ArithmeticCore.AbelianHeights2
