/- Reading edition
Defines the main propositions of the height argument, including Néron model local rings,
chart existence, form ideal bounds, base change invariance, and the implication chains
assembling them into the final bound.
-/

module
public import P.AbelianHeights.S.SmoothModelsAndFormConductors
public import P.AbelianHeights.T.ThetaPointHeightDiscriminantBound
public import P.AbelianHeights.F.FaltingsHeightUpperBounds
public import P.AbelianHeights.T.ThetaChartsAndFiniteLogNormBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Height Module FaltingsHeightBounds
open scoped Nat

def neronLocalRingContained : Prop := forallModelsOverNumberField fun L R _ _ _ A 𝒩 => 𝒩.IsNeron2 → ∀ O : Subalgebra (𝓞 L) A.functionField2,
  IsSmoothPlace2 L O → (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.localSectionsAt z ⊆ O

def properLocalRingDominated : Prop := forallModelsOverNumberField fun L R _ _ _ A 𝒩 => IsProper 𝒩.hom →
  ∀ O : ValuationSubring A.functionField2, (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.localSectionsAt z ⊆ O

def IsSmoothLocalModel (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] (O : Subalgebra (𝓞 L) K) : Prop :=
  IsLocalRing O ∧ IsFractionRing O K ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def localRingsAreSmooth : Prop := forallModelsOverNumberField fun L R _ _ _ A 𝒩 => ∀ z, ∃ O : Subalgebra (𝓞 L) A.functionField2,
  IsSmoothLocalModel L O ∧ 𝒩.localSectionsAt z = O ∧ ∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O

def formIntegralFromValuationRings : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (B : Subalgebra (𝓞 L) K) (ω : ⋀[K]^g Ω[K⁄L]), finrank K Ω[K⁄L] = g → IsSmoothLocalModel L B →
    (∀ O, IsSmoothPlace2 L O → B ≤ O → RegularOn2 L O ω) → RegularOn2 L B ω

def EquivariantFiltrationPair : Prop := ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L],
  ∃ (A : AbelianVariety2 L) (𝒩 : ImportedSmoothModel A R), 𝒩.IsNeron2 ∧ IsProper 𝒩.hom

def abelianBaseChangeExists : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] (a : L →+* L')
  (A : AbelianVariety2 L), ∃ (A' : AbelianVariety2 L') (ψ : A.functionField2 →+* A'.functionField2),
    IsCompositum2 a (algebraMap L _) (algebraMap L' _) ψ

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

structure IsSmoothFrameAbove (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (T : Fin g → K) : Prop where
  smooth : IsSmoothPlace2 L O
  above : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1
  mem : ∀ i, T i ∈ O
  indep : AlgebraicIndependent L T
  span : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
    KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)

def forallCompositumAbove (K : Type) [Field K] [Algebra L K] (w : HeightOneSpectrum (𝓞 L)) (P : ∀ (L' K' : Type) [Field L']
    [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], HeightOneSpectrum (𝓞 L') → Prop) : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L'] w',
    IsCompositum2 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') → IsAbovePlace2 w w' →
      P L' K' w'

def chartBaseChangeStable : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ) w
  (O : Subalgebra (𝓞 L) K) (T : Fin g → K), IsSmoothFrameAbove w O T → forallCompositumAbove K w fun _ K' _ _ _ _ _ w' =>
    ∃ O', IsSmoothFrameAbove w' O' (algebraMap K K' ∘ T) ∧ ∀ x ∈ O, algebraMap K K' x ∈ O'

def chartOfGaussValuation : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring K) (T : Fin g → K), AlgebraicIndependent L T →
  FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K → integralAtPlace w T O →
  (∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) →
  (∀ x ∈ O, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
    O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1) →
  ∃ O' : Subalgebra (𝓞 L) K, (O' : Set K) = O ∧ IsSmoothFrameAbove w O' T

def EventualScaledSmoothFrame (Q : ℕ → ℕ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (g δ l : ℕ) (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K), l.Prime → (l : 𝓞 L) ∈ w.asIdeal → Q δ l →
  (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → AlgebraicIndependent L u →
  FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
  finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
    ¬forallCompositumAbove K w fun L' K' _ _ _ _ _ w' => ¬∃ (u₀ : Fin g → L') (O : Subalgebra (𝓞 L') K'),
      (∀ i, w'.valuation L' (u₀ i) ≤ 1) ∧
        IsSmoothFrameAbove w' O fun i => (algebraMap K K' (u i) - algebraMap L' K' (u₀ i)) / c δ l

def chartFromScaledDerivations : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g l E : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (R : Subring K) (u : Fin g → R) (D : Fin g → Derivation L K K) (ev : R →+* L),
  l.Prime → (l : 𝓞 L) ∈ w.asIdeal → AlgebraicIndependent L (fun i => (u i : K)) → IsFractionRing R K →
  FiniteDimensional (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K →
  (∀ c : L, w.valuation L c ≤ 1 → ∃ h : algebraMap L K c ∈ R, ev ⟨_, h⟩ = c) → (∀ r, w.valuation L (ev r) ≤ 1) →
  (∀ i j, D j (u i) = if i = j then (l : K) ^ E else 0) → (∀ j, ∀ r ∈ R, D j r ∈ R) →
    ∃ O : Subalgebra (𝓞 L) K, IsSmoothFrameAbove w O fun i => (u i - algebraMap L K (ev (u i))) / l ^ (E + 2)

def EventualSmoothFrameOfDegreeLtPrime : Prop := EventualScaledSmoothFrame (· < ·) fun _ _ => 1
def scaledChartAllDegrees : Prop := EventualScaledSmoothFrame (fun _ _ => True) fun δ l => l ^ (2 * padicValNat l δ ! + 4)

def formIdealBoundedBySquares {ι : Type} (m : ImportedTopFormModel L K g) (y : ι → L) (a : L) : Prop :=
  Eventually2 L K fun L' K' _ _ _ _ _ => ∀ c ∈ smoothMultipliers2 L' (𝓞 L') (m.formIn2 L' K'), ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w' : HeightOneSpectrum (𝓞 L'),
      ∃ b, w'.valuation L' (c * j a) ≤ w'.valuation L' (j (y b)) ^ 2

def thetaFormIdealBound : Prop := ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : ThetaCharacteristic g M → L)
  (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
  (m m₀ : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (a : L) (N₁ δ : ℕ),
  ρ (.X (zeroCharacteristic hM)) ≠ 0 → y ≠ 0 → 0 < N₁ → refFormScaledIntegral hM ρ y m₀ N₁ →
  boundedDegreeRatios hM ρ δ → m.tripleForm = algebraMap L (thetaFunctionField hM ρ) a • m₀.tripleForm →
  (∀ x : thetaFunctionField hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    formIdealBoundedBySquares m y (a * (N₁ * δ ! ^ (6 * g) : ℕ))

def formIdealNonzero (m : ImportedTopFormModel L K g) : Prop :=
  Eventually2 L K fun L' K' _ _ _ _ _ => ∃ c ∈ smoothMultipliers2 L' (𝓞 L') (m.formIn2 L' K'), c ≠ 0

def formIdealHeightBound (m : ImportedTopFormModel L K g) (H : ℝ) : Prop :=
  Eventually2 L K fun L' K' _ _ _ _ _ => DegreeBelow2 m (smoothMultipliers2 L' (𝓞 L') (m.formIn2 L' K')) H

def heightBoundOfLocalArchBounds : Prop := ∀ (g : ℕ) (L K ι : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
  (m : ImportedTopFormModel L K g) (y : ι → L) (a : L) (N : ℕ) (b : ℝ), y ≠ 0 → a ≠ 0 → 0 < N → 0 < b → m.Regular2 →
  formIdealNonzero m → formIdealBoundedBySquares m y (a * N) → (∀ s : L →+* ℂ, Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b ≤
    Real.log (m.archSqNorm2 s).toReal / 2) → formIdealHeightBound m (2 * logHeight y / finrank ℚ L + Real.log N - Real.log b)

def formHeightBaseChangeInvariant : Prop := ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field E] [Algebra K E] [Field E'] [Algebra L E'] (ψ : E →+* E') (m : ImportedTopFormModel K E g) (m' : ImportedTopFormModel L E' g),
  IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') ψ → (∀ j, (m'.coord j : E') = ψ (m.coord j)) →
  (m'.coeff : E') = ψ m.coeff → (∀ s : L →+* ℂ, m'.archSqNorm2 s = m.archSqNorm2 (s.comp (algebraMap K L))) →
    (formIdealNonzero m' ↔ formIdealNonzero m) ∧ ∀ H, formIdealHeightBound m' H → formIdealHeightBound m H

def formIdealNonzeroUniform : Prop := uniformHeightStatement2 (fun _ _ _ => 0) fun _ _ _ _ m _ => formIdealNonzero m

def thetaModelHeightBound (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℝ) : Prop := ∀ g : ℕ, 0 < M₀ g ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ g ∣ M →
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (y : ThetaCharacteristic g M → L), isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    thetaIdealDefinedOver L i τ M → ∀ (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F), isThetaRealization L i τ M F ρ →
      ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 → formIdealNonzero m →
        formIdealHeightBound m (2 * logHeight y / finrank ℚ L + C g M)

def faltingsHeightLeFormBound : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : ImportedTopFormModel L K g) (H : ℝ), (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → m.Regular2 →
    formIdealHeightBound m H → m.relFaltingsHeight2 ≤ ((finrank ℚ L * H : ℝ) : EReal)

def degreeBound21 (M₁ : ℕ → ℕ → ℕ) (M₂ : ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let M := 8 * M₁ g n * M₂ g
  let D := torsionFieldDegreeBound2 M g d
  (g + 1) * (D * d * (D + D !)) + ∑ d' ∈ Finset.range (D * d + 1), C₁ g n M d' + C₂ g M

def neronConductorAssembly : Prop := neronLocalRingContained → properLocalRingDominated → localRingsAreSmooth → formIntegralFromValuationRings → MultipliersEqSmoothOfNeronOrProper
def SmoothFrameFromGaussValuation : Prop := gaussValuationExists → chartOfGaussValuation → EventualSmoothFrameOfDegreeLtPrime
def chartImpliesDerivationChart : Prop := chartOfGaussValuation → chartFromScaledDerivations
def derivationChartImpliesScaled : Prop := derivationDenominatorBound → chartFromScaledDerivations → scaledChartAllDegrees
def thetaBoundAssembly : Prop := gaussValuationExists → projectiveCoordNormalization → formInScalarMultiple → chartOfGaussValuation → chartBaseChangeStable →
  EventualSmoothFrameOfDegreeLtPrime → scaledChartAllDegrees → thetaFormIdealBound
def formNonzeroAssembly : Prop := valuationChartCover → regularFormChartExpansion → levelStructureFieldBound → thetaModelOfPeriodMatrix →
  baseChangeModel → formHeightBaseChangeInvariant → formIdealNonzeroUniform
def thetaHeightAssembly : Prop := thetaFormIdealBound → heightBoundOfLocalArchBounds → formHeightBaseChangeInvariant →
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), HasThetaModelData L N δ b → (∀ g, 0 < R g) →
    (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → AlgebraicElementsAreRational g M hM) → thetaModelHeightBound (fun g => L g * R g)
      fun g M => Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M))
def finalBoundAssembly : Prop := formHeightBaseChangeInvariant → formIdealNonzeroUniform → TorsionFieldInstance → thetaModelOfPeriodMatrix →
  baseChangeModel → DiscriminantBoundInstance → ThetaIdealDefinedOverField →
  ∀ M₁ M₂ C₁ (C₂ : ℕ → ℕ → ℕ), VectorFiltrationSystem.thetaHeightDiscriminantBound2 M₁ C₁ → (thetaModelHeightBound M₂ fun g M => C₂ g M) →
    conductorHeightBound (degreeBound21 M₁ M₂ C₁ C₂)
def neronHeightTransfer : Prop := MultipliersEqSmoothOfNeronOrProper → ∀ C, conductorHeightBound C → modelHeightBound C
def faltingsComparisonAssembly : Prop := chartBaseChangeStable → LogNormBoundDescendsInTower → LocalLogNormBoundViaExtension → faltingsHeightLeFormBound

end ArithmeticCore.AbelianHeights2.Neron2
