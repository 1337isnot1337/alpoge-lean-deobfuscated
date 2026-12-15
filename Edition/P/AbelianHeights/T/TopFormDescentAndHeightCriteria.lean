/- Reading edition
Defines criteria for Galois descent of top forms, theta model regularity, archimedean norm
evaluation, and existence and invariance of relative Faltings heights.
-/

module
public import P.AbelianHeights.T.TwistedThetaModelInterfaces
public import P.AbelianHeights.T.ThetaFunctionsOnAbelianVarieties
public import P.AbelianHeights.T.ThetaModelFaltingsHeightFiniteness

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Module MvPolynomial MeasureTheory

variable {g M : ℕ}

def fixesImagePreservesScalars {L E E' : Type} [Field L] [Field E] [Field E'] [Algebra L E']
    (φ : E →+* E') (Γ : E' ≃+* E') : Prop :=
  (∀ x, Γ (φ x) = φ x) ∧ ∀ a : L, Γ (algebraMap L E' a) ∈ Set.range (algebraMap L E')

def thetaEmbeddingData {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) : Prop :=
  sourceSiegel τ ∧ (∀ c, ‖ε c‖ = 1) ∧ RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε ∧
    (∀ P ∈ RingHom.ker ρ, aeval (fun c => thetaRatio2 hM ρ c) P = 0) ∧
    twistedPointsParametrized ρ s τ σ ε ∧ separatesPointsAe hM ρ s τ σ ε

def compositumAutomorphismLift : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ γ : L ≃ₐ[K] L, ∃ Γ : E' ≃+* E', (∀ x, Γ (φ x) = φ x) ∧
      ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)

def compositumFixedField : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', (∀ Γ : E' ≃+* E', fixesImagePreservesScalars (L := L) φ Γ → Γ e = e) →
      e ∈ Set.range φ

def compositumEigenvectorDescent : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', e ≠ 0 →
      (∀ Γ : E' ≃+* E', fixesImagePreservesScalars (L := L) φ Γ → ∃ c : L,
        Γ e = algebraMap L E' c * e) →
      ∃ l : L, l ≠ 0 ∧ algebraMap L E' l * e ∈ Set.range φ

def eigenvectorDescentOfLiftAndFixedField : Prop :=
  compositumAutomorphismLift → compositumFixedField → compositumEigenvectorDescent

def conjugateTopFormModel : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ m : ImportedTopFormModel L E' g, ∃ n : ImportedTopFormModel L E' g,
      (∀ j, (n.coord j : E') = Γ (m.coord j)) ∧ (n.coeff : E') = Γ m.coeff ∧
      ∀ s : L →+* ℂ, n.archSqNorm2 s = m.archSqNorm2 (s.comp (γ : L →+* L))

def tripleFormNonzeroAndProportional : Prop :=
  ∀ (g : ℕ) (L E : Type) [Field L] [CharZero L] [Field E] [Algebra L E] (m m' : ImportedTopFormModel L E g),
    m.tripleForm ≠ 0 ∧ ∃ e : E, e ≠ 0 ∧ m.tripleForm = e • m'.tripleForm

def tripleFormRelationConjugation : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ (m m' n n' : ImportedTopFormModel L E' g) (e : E'),
      (∀ j, (n.coord j : E') = Γ (m.coord j)) → (n.coeff : E') = Γ m.coeff →
      (∀ j, (n'.coord j : E') = Γ (m'.coord j)) → (n'.coeff : E') = Γ m'.coeff →
      m.tripleForm = e • m'.tripleForm → n.tripleForm = Γ e • n'.tripleForm

def tripleFormSmul : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : ImportedTopFormModel L K g) (c : L)
    (hc : c ≠ 0), (m.smul c hc).tripleForm = algebraMap L K c • m.tripleForm

def topFormModelExistenceDescent : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    Nonempty (ImportedTopFormModel L E' g) → Nonempty (ImportedTopFormModel K E g)

def regularModelGaloisDescent : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ m m' : ImportedTopFormModel L E' g, m.Regular2 → m'.Regular2 →
      ∃ a : L, a ≠ 0 ∧ m.tripleForm = algebraMap L E' a • m'.tripleForm) →
    (∀ (m m' : ImportedTopFormModel L E' g) (a : L), a ≠ 0 → m.tripleForm = algebraMap L E' a • m'.tripleForm →
      m'.Regular2 → m.Regular2) →
    (∃ m₁ : ImportedTopFormModel L E' g, m₁.Regular2) → Nonempty (ImportedTopFormModel K E g) →
    ∃ m : ImportedTopFormModel K E g, m.Regular2 ∧ ∃ m' : ImportedTopFormModel L E' g, m'.Regular2 ∧
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.archSqNorm2 s = m.archSqNorm2 (s.comp (algebraMap K L))

def regularModelDescentOfEigenvectors : Prop :=
  baseChangeModel → compositumEigenvectorDescent → conjugateTopFormModel → tripleFormNonzeroAndProportional → tripleFormRelationConjugation →
    regularModelGaloisDescent

def relFaltingsHeightBaseChange : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : ImportedTopFormModel K E g) (m' : ImportedTopFormModel L E' g), m.Regular2 → m'.Regular2 →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      (∀ s : L →+* ℂ, m'.archSqNorm2 s = m.archSqNorm2 (s.comp (algebraMap K L))) →
      m'.relFaltingsHeight2 = ((finrank K L : ℝ) : EReal) * m.relFaltingsHeight2

def heightBaseChangeOfLocalFormulas : Prop :=
  finLogNormBaseChange → localSumBaseChange → sumEmbeddingsBaseChange →
    relFaltingsHeightBaseChange

def thetaChartFiberSumBound : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g),
    thetaEmbeddingData hM ρ s τ σ ε → homogeneousRatioModel hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ volume (periodParallelotope τ M \ U) = 0 ∧ DifferentiableOn ℂ X U ∧
      DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = modelJacobianFunction hM m s τ σ ε u) ∧
      (∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ periodParallelotope τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2) ∧
      ∀ᵐ z : Fin g → ℂ,
        ∑' u : {u // u ∈ U ∩ periodParallelotope τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
          ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

def thetaChartFiberSumBoundOfInputs : Prop :=
  periodCellFundamentalDomain → thetaQuasiPeriodicity → thetaChartFiberSumBound

def archSqNormOfConstantJacobian : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (c : ℂ),
    thetaEmbeddingData hM ρ s τ σ ε → ρ (X (zeroCharacteristic hM)) ≠ 0 →
    (∀ᵐ z, modelJacobianFunction hM m s τ σ ε z = c) →
    m.archSqNorm2 s = (‖c‖₊ : ENNReal) ^ 2 * volume (periodParallelotope τ M)

def archSqNormFormulaOfChartBounds : Prop :=
  periodCellMeasurable → areaFormulaInequality → thetaChartFiberSumBound → homogeneousModelExtension →
    archSqNormOfLe → archSqNormOfConstantJacobian

def thetaKernelVanishesOnRatios : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
    sourceSiegel τ → isThetaRealization L i τ M F ρ →
    ∀ P ∈ RingHom.ker ρ, aeval (fun c => thetaRatio2 hM ρ c) P = 0

def kernelVanishesOfHomogeneity : Prop :=
  thetaIdealHomogeneous → baseCoordNotInIdeal → thetaKernelVanishesOnRatios

def thetaEmbeddingDataAtAllEmbeddings : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ s : L →+* ℂ,
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
            (ε : ThetaCharacteristic g M → ℂ), thetaEmbeddingData hM ρ s τ' σ ε

def regularOfProportionalTripleForm : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ (m m' : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (a : L),
          a ≠ 0 → m.tripleForm = algebraMap L (thetaFunctionField hM ρ) a • m'.tripleForm → m'.Regular2 →
          m.Regular2

def regularOfJacobianScaling : Prop :=
  thetaEmbeddingDataAtAllEmbeddings → jacobianScalesWithForm → evalAlgebraMapAe → regularJacobianConstAe →
    baseCoordNotInIdeal → archSqNormOfConstantJacobian → regularOfProportionalTripleForm

def archSqNormEqOfSameForm : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m m' : ImportedTopFormModel L (thetaFunctionField hM ρ) g,
          m'.Regular2 → m.representsSameForm m' → ∀ s : L →+* ℂ, m.archSqNorm2 s = m'.archSqNorm2 s

def archSqNormEqOfJacobianFormula : Prop :=
  thetaEmbeddingDataAtAllEmbeddings → jacobianScalesWithForm → evalAlgebraMapAe → regularJacobianConstAe →
    baseCoordNotInIdeal → archSqNormOfConstantJacobian → archSqNormEqOfSameForm

def regularThetaFormsProportional : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m m' : ImportedTopFormModel L (thetaFunctionField hM ρ) g,
          m.Regular2 → m'.Regular2 →
          ∃ a : L, a ≠ 0 ∧ m.tripleForm = algebraMap L (thetaFunctionField hM ρ) a • m'.tripleForm

def thetaProportionalityOfModelInputs : Prop :=
  regularFormRationalMultiple → (∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ConjugateJacobianNormalization g M hM) → thetaModelInputs → TwistPhaseBasicProperties → TrivialTwistRelationIdeal →
    regularThetaFormsProportional

def regularThetaHeightIndependent : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m m' : ImportedTopFormModel L (thetaFunctionField hM ρ) g,
          m.Regular2 → m'.Regular2 → m.relFaltingsHeight2 = m'.relFaltingsHeight2

def thetaHeightEqOfNormFormulas : Prop :=
  regularThetaFormsProportional → finLogNormUpperBoundAndFiniteSupport → finLogNormNeBotStatement → finLogNormSmul → archSqNormEqOfSameForm →
    tripleFormSmul → formInEqOfTripleEq → archSqNormSmul → regularThetaHeightIndependent

def existsRegularModelFiniteHeight : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K),
    A.hasSiegelPeriodMatrix → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.HasGoodReductionAt2 w) → ∃ m : ImportedTopFormModel K A.functionField2 A.dim, m.Regular2 ∧
      ∃ h : ℝ, m.relFaltingsHeight2 = (h : EReal)

def regularModelHeightIndependent : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K),
    A.hasSiegelPeriodMatrix → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.HasGoodReductionAt2 w) → ∀ m m' : ImportedTopFormModel K A.functionField2 A.dim,
      m.Regular2 → m'.Regular2 → m.relFaltingsHeight2 = m'.relFaltingsHeight2

end ArithmeticCore.AbelianHeights2
