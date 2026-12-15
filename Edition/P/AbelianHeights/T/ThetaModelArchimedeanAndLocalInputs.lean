/- Reading edition
Defines period parallelotopes, lattice shifts and the hypotheses for theta-function
models, then states archimedean Jacobian constancy, rational-multiple rigidity, base
change and finite-place logarithmic bounds used to compare heights.
-/

module
public import P.AbelianHeights.L.LocalLogNormHeightCriteria
public import P.AbelianHeights.G.GaussValuationAndDlogDenominators
public import P.AbelianHeights.A.AbelianVarietyPeriodsAndTorsion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial IsDedekindDomain NumberField MeasureTheory

variable {g M : ℕ}

def periodParallelotope (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) : Set (Fin g → ℂ) :=
  {z | ∃ p q : Fin g → ℝ, (∀ j, p j ∈ Set.Ico 0 r ∧ q j ∈ Set.Ico 0 r) ∧
    z = (fun j => (p j : ℂ)) + Matrix.mulVec τ fun j => (q j : ℂ)}

def scaledLatticeVector (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (fun j => (M : ℂ) * p j) + Matrix.mulVec τ fun j => (M : ℂ) * q j

def separatesPointsAe {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) : Prop :=
  ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧ ∀ z ∈ periodParallelotope τ' M \ Z, ∀ z' ∈ periodParallelotope τ' M \ Z,
    z ≠ z' → ∃ c, evalFieldElement s τ' σ ε ρ (ρ (X c) / ρ (X (zeroCharacteristic hM))) z ≠
      evalFieldElement s τ' σ ε ρ (ρ (X c) / ρ (X (zeroCharacteristic hM))) z'

def refFormScaledIntegral {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (y : ThetaCharacteristic g M → L)
    (m₀ : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (N₁ : ℕ) : Prop :=
  ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K'] [Algebra L' K']
    [Algebra (thetaFunctionField hM ρ) K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L (thetaFunctionField hM ρ) K'] (b : ThetaCharacteristic g M)
    (a : Fin (g + 1) → ThetaCharacteristic g M → L') (β : K'),
    y b ≠ 0 → linearThetaCombination hM ρ (a 0) ≠ (0 : K') → m₀.formIn2 L' K' ≠ 0 →
    exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K'
        (linearThetaCombination hM ρ (a j.succ) / linearThetaCombination hM ρ (a 0))) =
      β • (algebraMap L K' (y b ^ 2) • m₀.formIn2 L' K') →
    IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun idx : Fin (g + 1) × ThetaCharacteristic g M => algebraMap L' K' (a idx.1 idx.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (thetaFunctionField hM ρ) K' (thetaRatio2 hM ρ c) /
          linearThetaCombination hM ρ (a 0))))
      ((N₁ : K') * β)

def boundedDegreeRatios {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (δ : ℕ) : Prop :=
  ∀ (L'' : Type) [Field L''] [Algebra L L''] (K'' : Type) [Field K''] [Algebra L'' K'']
    [Algebra (thetaFunctionField hM ρ) K''] [Algebra L K''] [IsScalarTower L L'' K'']
    [IsScalarTower L (thetaFunctionField hM ρ) K''] (a : Fin (g + 1) → ThetaCharacteristic g M → L''),
    IntermediateField.adjoin L'' (Set.range (algebraMap (thetaFunctionField hM ρ) K'')) = ⊤ →
    AlgebraicIndependent L'' (fun j : Fin g =>
      linearThetaCombination hM ρ (a j.succ) / linearThetaCombination hM ρ (a 0) : Fin g → K'') →
    FiniteDimensional (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (linearThetaCombination hM ρ (a j.succ) / linearThetaCombination hM ρ (a 0) : K''))) K'' ∧
      Module.finrank (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (linearThetaCombination hM ρ (a j.succ) / linearThetaCombination hM ρ (a 0) : K''))) K'' ≤ δ

def hasNormalizedRefForm {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (y : ThetaCharacteristic g M → L)
    (N₁ : ℕ) : Prop :=
  ∃ m₀ : ImportedTopFormModel L (thetaFunctionField hM ρ) g, refFormScaledIntegral hM ρ y m₀ N₁ ∧
    ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
      (ε : ThetaCharacteristic g M → ℂ) (κ : ℂ), sourceSiegel τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
      RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ ε ∧
      (fun c => ε c * thetaConstant M τ' (σ c)) = κ • (s ∘ y) ∧
      ∀ᵐ z, modelJacobianFunction hM m₀ s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def normalizedRefAfterQuarticExt (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        thetaIdealDefinedOver L i τ M →
        ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (_ : Algebra L L₁) (i₁ : L₁ →+* ℂ),
          i₁.comp (algebraMap L L₁) = i ∧ Module.finrank L L₁ ≤ 4 ∧
          ∀ (F₁ : Type) [Field F₁] [Algebra L₁ F₁]
            (ρ₁ : MvPolynomial (ThetaCharacteristic g M) L₁ →ₐ[L₁] F₁), isThetaRealization L₁ i₁ τ M F₁ ρ₁ →
            hasNormalizedRefForm hM ρ₁ (algebraMap L L₁ ∘ y) N₁

def thetaNullDetLowerBound (g M : ℕ) (b₀ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    b₀ ≤ (⨆ c, ‖thetaConstant M τ c‖) ^ 4 * (τ.map Complex.im).det

def constantFunctionsRational (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ), sourceSiegel τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ ε →
          ∀ k : thetaFunctionField hM ρ, (∃ c : ℂ, ∀ᵐ z, evalFieldElement s τ' σ ε ρ (k : F) z = c) →
            k ∈ Set.range (algebraMap L (thetaFunctionField hM ρ))

def uniformDegreeBound (g M : ℕ) (hM : 0 < M) (δ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → boundedDegreeRatios hM ρ δ

def thetaCoordsSeparatePoints (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ), sourceSiegel τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ ε → separatesPointsAe hM ρ s τ' σ ε

def thetaModelInputs : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N₁ δ : ℕ) (b₀ : ℝ), 0 < N₁ ∧ 0 < b₀ ∧ normalizedRefAfterQuarticExt g M hM N₁ ∧
      thetaNullDetLowerBound g M b₀ ∧ constantFunctionsRational g M hM ∧
      uniformDegreeBound g M hM δ ∧ thetaCoordsSeparatePoints g M hM

def evalAlgebraMapAe : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ),
    sourceSiegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ ε →
    ∀ a : L, ∀ᵐ z, evalFieldElement s τ' σ ε ρ (algebraMap L F a) z = s a

def jacobianScalesWithForm : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ)
    (m m' : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (e : thetaFunctionField hM ρ),
    sourceSiegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ ε →
    ImportedTopFormModel.tripleForm m = e • ImportedTopFormModel.tripleForm m' →
    ∀ᵐ z, modelJacobianFunction hM m s τ' σ ε z =
      evalFieldElement s τ' σ ε ρ (e : F) z * modelJacobianFunction hM m' s τ' σ ε z

def constJacobianNormLowerBound : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ)
    (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (c : ℂ),
    sourceSiegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ ε →
    separatesPointsAe hM ρ s τ' σ ε → (∀ᵐ z, modelJacobianFunction hM m s τ' σ ε z = c) →
    ENNReal.ofReal (τ'.map Complex.im).det * (‖c‖₊ : ENNReal) ^ 2 ≤ m.archSqNorm2 s

def regularJacobianConstAe : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ)
    (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g),
    sourceSiegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ ε →
    separatesPointsAe hM ρ s τ' σ ε → m.Regular2 → ∃ c : ℂ, ∀ᵐ z, modelJacobianFunction hM m s τ' σ ε z = c

def l2QuotientEntire : Prop :=
  ∀ (g : ℕ) (P Q : (Fin g → ℂ) → ℂ), Differentiable ℂ P → Differentiable ℂ Q → (∀ᵐ z, Q z ≠ 0) →
    (∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤) →
    ∃ H : (Fin g → ℂ) → ℂ, Differentiable ℂ H ∧ ∀ z, P z = H z * Q z

def jacobianPeriodicQuotient : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ)
    (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g),
    sourceSiegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ ε →
    separatesPointsAe hM ρ s τ' σ ε → m.Regular2 →
    ∃ P Q : (Fin g → ℂ) → ℂ, Differentiable ℂ P ∧ Differentiable ℂ Q ∧ (∀ᵐ z, Q z ≠ 0) ∧
      (∀ᵐ z, modelJacobianFunction hM m s τ' σ ε z = P z / Q z) ∧
      (∀ p q, ∀ᵐ z, P (z + scaledLatticeVector τ' M p q) * Q z =
        P z * Q (z + scaledLatticeVector τ' M p q)) ∧
      ∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤

def jacobianConstOfQuotient : Prop :=
  l2QuotientEntire → jacobianPeriodicQuotient → regularJacobianConstAe

def regularFormRationalMultiple : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ)
    (m m₀ : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (c₀ : ℂ),
    sourceSiegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ ε →
    separatesPointsAe hM ρ s τ' σ ε →
    (∀ k : thetaFunctionField hM ρ, (∃ c : ℂ, ∀ᵐ z, evalFieldElement s τ' σ ε ρ (k : F) z = c) →
      k ∈ Set.range (algebraMap L (thetaFunctionField hM ρ))) →
    c₀ ≠ 0 → (∀ᵐ z, modelJacobianFunction hM m₀ s τ' σ ε z = c₀) → m.Regular2 →
    ∃ a : L, a ≠ 0 ∧ ImportedTopFormModel.tripleForm m = algebraMap L (thetaFunctionField hM ρ) a • ImportedTopFormModel.tripleForm m₀

def rationalMultipleOfJacobian : Prop :=
  jacobianScalesWithForm → regularJacobianConstAe → regularFormRationalMultiple

def archimedeanLogBound : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (y : ThetaCharacteristic g M → L) (a : L) (κ : ℂ) (b₀ : ℝ)
    (A : ENNReal), a ≠ 0 → 0 < b₀ → (∀ c, ‖ε c‖ = 1) →
    (fun c => ε c * thetaConstant M τ' (σ c)) = κ • (s ∘ y) →
    b₀ ≤ (⨆ c, ‖thetaConstant M τ' c‖) ^ 4 * (τ'.map Complex.im).det → A ≠ ⊤ →
    ENNReal.ofReal (τ'.map Complex.im).det *
        (‖s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g‖₊ : ENNReal) ^ 2 ≤ A →
    Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) ≤
      (1 / 2 : ℝ) * Real.log A.toReal

def formInScalarMultiple : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m m₀ : ImportedTopFormModel L K g)
    (a : L) (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L L' K'] [IsScalarTower L K K'],
    ImportedTopFormModel.tripleForm m = algebraMap L K a • ImportedTopFormModel.tripleForm m₀ →
    m.formIn2 L' K' = algebraMap L K' a • m₀.formIn2 L' K'

def finitePlaceLogBound : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : ThetaCharacteristic g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (m m₀ : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (a : L) (N₁ δ : ℕ),
    ρ (X (zeroCharacteristic hM)) ≠ 0 → y ≠ 0 → a ≠ 0 → 0 < N₁ → refFormScaledIntegral hM ρ y m₀ N₁ →
    boundedDegreeRatios hM ρ δ →
    ImportedTopFormModel.tripleForm m = algebraMap L (thetaFunctionField hM ρ) a • ImportedTopFormModel.tripleForm m₀ →
    ∀ (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
      (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (thetaFunctionField hM ρ) K']
      [IsScalarTower L L' K'] [IsScalarTower L (thetaFunctionField hM ρ) K']
      (w' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap
        (IsScalarTower.toAlgHom L (thetaFunctionField hM ρ) K') (IsScalarTower.toAlgHom L L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap (thetaFunctionField hM ρ) K')) = ⊤ →
      IsAbovePlace2 w w' →
      ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
        (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
        (m.logNormSet2 w w' O).Nonempty ∧ ∀ t ∈ m.logNormSet2 w w' O,
          Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
            Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t

def localHeightBounds : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → hasNormalizedRefForm hM ρ y N₁ →
        ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          ∃ a : L, a ≠ 0 ∧
            (∀ w : HeightOneSpectrum (𝓞 L),
              ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.finLogNorm2 w) ∧
            ∀ s : L →+* ℂ,
              ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s)

def finitePlaceBoundOfInputs : Prop :=
  gaussValuationExists → projectiveCoordNormalization → dlogDenominatorBound → LogNormBoundDescendsInTower → formInScalarMultiple →
    finitePlaceLogBound

def baseChangeThetaModel : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (i₁ : L₁ →+* ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
    sourceSiegel τ → i₁.comp (algebraMap L L₁) = i → isThetaRealization L i τ M F ρ →
    thetaIdealDefinedOver L i τ M →
    (∀ k : thetaFunctionField hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (thetaFunctionField hM ρ))) →
    ∃ (F₁ : Type) (_ : Field F₁) (_ : Algebra L₁ F₁)
      (ρ₁ : MvPolynomial (ThetaCharacteristic g M) L₁ →ₐ[L₁] F₁)
      (φ : thetaFunctionField hM ρ →+* thetaFunctionField hM ρ₁),
      isThetaRealization L₁ i₁ τ M F₁ ρ₁ ∧ thetaIdealDefinedOver L₁ i₁ τ M ∧
        IsCompositum2 (algebraMap L L₁) (algebraMap L (thetaFunctionField hM ρ))
          (algebraMap L₁ (thetaFunctionField hM ρ₁)) φ

def logHeightScalesByDegree : Prop :=
  ∀ (L L₁ : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁] (ι : Type)
    [Fintype ι] (y : ι → L),
    Height.logHeight (algebraMap L L₁ ∘ y) = Module.finrank L L₁ * Height.logHeight y

end ArithmeticCore.AbelianHeights2
