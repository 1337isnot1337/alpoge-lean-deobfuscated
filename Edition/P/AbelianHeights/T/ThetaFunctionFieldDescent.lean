/- Reading edition
Defines propositions about theta relation ideals, including primality, transcendence
degree g+1, embedding-independent primality, rationality of algebraic elements, and
descent of almost-everywhere analytic relations, plus their reduction implications.
-/

module
public import P.AbelianHeights.R.RegularFormChartExpansionAssembly
public import P.AbelianHeights.T.ThetaModelArchimedeanAndLocalInputs
public import P.AbelianHeights.P.ProjectiveThetaRigidityCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField MeasureTheory

def AnalyticRelationsDescend (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ →
        ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
          (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ), sourceSiegel τ' →
          (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ ε →
          ∀ (n : ℕ) (r : Fin n → thetaFunctionField hM ρ) (c : Fin n → ℂ), c ≠ 0 →
            (∀ᵐ z, ∑ j, c j * evalFieldElement s τ' σ ε ρ ((r j : thetaFunctionField hM ρ) : F) z = 0) →
              ∃ e : Fin n → thetaFunctionField hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
                ∑ j, e j * r j = 0

def AlgebraicElementsAreRational (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → thetaIdealDefinedOver L i τ M →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ k : thetaFunctionField hM ρ, IsAlgebraic L k →
          k ∈ Set.range (algebraMap L (thetaFunctionField hM ρ))

def FunctionFieldDescentReduction : Prop :=
  ThetaSeriesAnalyticity → analyticZeroSetNull →
    ∀ (g M : ℕ) (hM : 0 < M), AnalyticRelationsDescend g M hM → AlgebraicElementsAreRational g M hM →
      constantFunctionsRational g M hM

def ComplexThetaIdealInBaseChange (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        thetaRelationIdeal ℂ (RingHom.id ℂ) τ M ≤
          Ideal.map (MvPolynomial.map i) (thetaRelationIdeal L i τ M)

def ThetaIdealBaseChangeEventually : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ComplexThetaIdealInBaseChange g M

def ThetaSectionDimensionBound : Prop :=
  ∀ (g N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < N → 0 < k → sourceSiegel τ →
    Module.finrank ℂ (Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (ThetaCharacteristic g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (thetaVector N τ z) G}) ≤ (k * N ^ 2) ^ g

def ThetaRelationIdealPrime : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ), sourceSiegel τ →
      (thetaRelationIdeal2 ℂ (RingHom.id ℂ) τ M σ ε).IsPrime

def ThetaIdealPrimeReduction : Prop :=
  ThetaSeriesAnalyticity → ThetaRelationIdealPrime

def ThetaQuotientTranscendenceDegree : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ), 1 ≤ g → 2 ≤ M → 2 ∣ M → sourceSiegel τ → (∀ c, ε c ≠ 0) →
      (∃ v : Fin (g + 1) →
          MvPolynomial (ThetaCharacteristic g M) ℂ ⧸ thetaRelationIdeal2 ℂ (RingHom.id ℂ) τ M σ ε,
        AlgebraicIndependent ℂ v) ∧
      ∀ v : Fin (g + 2) →
          MvPolynomial (ThetaCharacteristic g M) ℂ ⧸ thetaRelationIdeal2 ℂ (RingHom.id ℂ) τ M σ ε,
        ¬ AlgebraicIndependent ℂ v

def TranscendenceDegreeReduction : Prop :=
  ThetaSeriesAnalyticity → ThetaTranslationFormula → EvenLevelThetaFirstJetIndependence → ThetaSectionDimensionBound →
    ThetaQuotientTranscendenceDegree

def PrimalityIndependentOfEmbedding : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι]
    (P : Ideal (MvPolynomial ι L)) (i s : L →+* ℂ),
      (Ideal.map (MvPolynomial.map i) P).IsPrime → (Ideal.map (MvPolynomial.map s) P).IsPrime

def PrimeEqualityByDimension : Prop :=
  ∀ (ι : Type) [Fintype ι] (P Q : Ideal (MvPolynomial ι ℂ)) (n : ℕ), P.IsPrime → Q.IsPrime →
    P ≤ Q → (∃ v : Fin n → MvPolynomial ι ℂ ⧸ Q, AlgebraicIndependent ℂ v) →
    (∀ v : Fin (n + 1) → MvPolynomial ι ℂ ⧸ P, ¬ AlgebraicIndependent ℂ v) → P = Q

def RationalityFromPrimality : Prop :=
  ThetaRelationIdealPrime → ∀ (g M : ℕ) (hM : 0 < M), AlgebraicElementsAreRational g M hM

def AnalyticDescentReduction : Prop :=
  ThetaSeriesAnalyticity → analyticZeroSetNull → ThetaRelationIdealPrime → ThetaQuotientTranscendenceDegree →
    PrimalityIndependentOfEmbedding → PrimeEqualityByDimension → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      AnalyticRelationsDescend g M hM

def AnalyticDescentGenusZero : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), AnalyticRelationsDescend 0 M hM

def ThetaConclusionAssembly : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → AnalyticRelationsDescend g M hM) →
    ThetaIdealBaseChangeEventually → aeRelationsAlgebraic

end ArithmeticCore.AbelianHeights2
