/- Reading edition
Defines twisted theta vectors and the propositional interfaces for period cells,
quasi-periodicity, area formulas, conjugate ideal transfer, archimedean norm bounds and
existence of regular models with finite heights.
-/

module
public import P.AbelianHeights.G.GaloisConjugationOfThetaConstants

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def twistedThetaVector (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ) (z : Fin g → ℂ) :
    ThetaCharacteristic g M → ℂ :=
  fun c => ε c * thetaSeries M τ z (σ c)

def twistedPointsParametrized {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) : Prop :=
  ∀ p : ThetaCharacteristic g M → ℂ, p ≠ 0 → (∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0) →
    ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ p = κ • twistedThetaVector M τ σ ε z

def homogeneousRatioModel {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}
    (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g) : Prop :=
  (∀ c, thetaRatio2 hM ρ c ∈ m.ring) ∧
    ∀ r ∈ m.ring, ∃ (d : ℕ) (A B : MvPolynomial (ThetaCharacteristic g M) L), A.IsHomogeneous d ∧
      B.IsHomogeneous d ∧ ρ B ≠ 0 ∧ ((r : thetaFunctionField hM ρ) : F) = ρ A / ρ B ∧
      ∃ β ∈ m.ring, ((β : thetaFunctionField hM ρ) : F) = ρ (X (zeroCharacteristic hM)) ^ d / ρ B

def periodCellMeasurable : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ), sourceSiegel τ →
    MeasurableSet (periodParallelotope τ r) ∧ volume (periodParallelotope τ r) < ⊤

def periodCellFundamentalDomain : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → sourceSiegel τ → ∀ u : Fin g → ℂ,
    ∃ p q : Fin g → ℤ, u + scaledLatticeVector τ M p q ∈ periodParallelotope τ M

def thetaQuasiPeriodicity : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ), 0 < M → sourceSiegel τ → ∀ (u : Fin g → ℂ) (p q : Fin g → ℤ),
    ∃ e : ℂ, e ≠ 0 ∧ twistedThetaVector M τ σ ε (u + scaledLatticeVector τ M p q) =
      e • twistedThetaVector M τ σ ε u

def areaFormulaInequality : Prop :=
  ∀ (g : ℕ) (U A : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
    IsOpen U → MeasurableSet A → DifferentiableOn ℂ X U → ContinuousOn H U →
    ∫⁻ z, ∑' u : {u // u ∈ U ∩ A ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
      ∫⁻ u in U ∩ A, (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 * (‖H u‖₊ : ENNReal) ^ 2

def conjugateIdealTransfer : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ), (∀ a, φ (i a) = s a) →
    (∀ P : MvPolynomial (ThetaCharacteristic g M) ℂ,
      (∀ z, eval (fun c => thetaSeries M τ z c) P = 0) ↔
        ∀ z, eval (twistedThetaVector M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    thetaRelationIdeal L i τ M = thetaRelationIdeal2 L s τ' M σ ε ∧
      ∀ (y : ThetaCharacteristic g M → L) (scale31 κ₁ : ℂ), thetaConstant M τ = scale31 • (i ∘ y) →
        (fun c => ε c * thetaConstant M τ' (σ c)) = κ₁ • (φ ∘ thetaConstant M τ) →
        (fun c => ε c * thetaConstant M τ' (σ c)) = (κ₁ * φ scale31) • (s ∘ y)

def conjugateParametrizationTransfer : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ), (∀ c, ε c ≠ 0) → (∀ a, φ (i a) = s a) →
    thetaIdealDefinedOver L i τ M →
    (∀ P : MvPolynomial (ThetaCharacteristic g M) ℂ,
      (∀ z, eval (fun c => thetaSeries M τ z c) P = 0) ↔
        ∀ z, eval (twistedThetaVector M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    (∀ p : ThetaCharacteristic g M → ℂ, p ≠ 0 →
      (∀ P ∈ thetaRelationIdeal ℂ (RingHom.id ℂ) τ' M, eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * thetaSeries M τ' z c) →
    ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
      isThetaRealization L i τ M F ρ → twistedPointsParametrized ρ s τ' σ ε

def twistScalarNonzero : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (v : ThetaCharacteristic g M → ℂ) (κ : ℂ) (b₀ : ℝ), 0 < b₀ →
    (∀ c, ‖ε c‖ = 1) → b₀ ≤ (⨆ c, ‖thetaConstant M τ c‖) ^ 4 * (τ.map Complex.im).det →
    (fun c => ε c * thetaConstant M τ (σ c)) = κ • v → κ ≠ 0

def homogeneousModelExtension : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F), ρ (X (zeroCharacteristic hM)) ≠ 0 →
    ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g,
      ∃ m' : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.ring ≤ m'.ring ∧
        (∀ j, (m.coord j : thetaFunctionField hM ρ) = m'.coord j) ∧
        (m.coeff : thetaFunctionField hM ρ) = m'.coeff ∧ homogeneousRatioModel hM m'

def fiberSumComparison : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g),
    sourceSiegel τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    twistedPointsParametrized ρ s τ σ ε → homogeneousRatioModel hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ DifferentiableOn ℂ X U ∧ DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = modelJacobianFunction hM m s τ σ ε u) ∧
      ∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ periodParallelotope τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2

def fiberComparisonFromPeriodicity : Prop :=
  periodCellFundamentalDomain → thetaQuasiPeriodicity → fiberSumComparison

def archimedeanNormBound : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (c : ℂ),
    sourceSiegel τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    twistedPointsParametrized ρ s τ σ ε → homogeneousRatioModel hM m →
    (∀ᵐ z, modelJacobianFunction hM m s τ σ ε z = c) →
    m.archSqNorm2 s ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (periodParallelotope τ M)

def normBoundFromAreaFormula : Prop :=
  periodCellMeasurable → areaFormulaInequality → fiberSumComparison → archimedeanNormBound

def genusZeroRegularModel : Prop :=
  ∀ (M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic 0 M) L →ₐ[L] F), ρ (X (zeroCharacteristic hM)) ≠ 0 →
    ∃ m : ImportedTopFormModel L (thetaFunctionField hM ρ) 0, m.Regular2

def regularModelExists : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∃ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2

def regularModelFiniteHeight : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∃ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g,
          m.Regular2 ∧ ∃ h : ℝ, m.relFaltingsHeight2 = (h : EReal)

end ArithmeticCore.AbelianHeights2
