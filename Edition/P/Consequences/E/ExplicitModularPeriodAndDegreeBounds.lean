/- Reading edition
Defines explicit constants and conditional estimates linking divisor counts, cusp form
bounds, modular translates, and period multipliers to degree bounds for elliptic curves.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds
public import P.Consequences.E.EllipticLSeriesPeriodBoundStatements

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

def doubleSuccPowTwoPowSucc (n : ℕ) : ℕ := (2 * (n + 1)) ^ 2 ^ (n + 1)

def stripBoundConstant (C : ℕ → ℕ) (n : ℕ) : ℕ := C (2 * n + 1) ^ 2

def peterssonBoundConstant (S C : ℕ → ℕ) (n : ℕ) : ℕ := 64 * S (4 * n + 3) * C (4 * n + 3)

def explicitPeterssonConstant : ℕ → ℕ := peterssonBoundConstant (stripBoundConstant doubleSuccPowTwoPowSucc) doubleSuccPowTwoPowSucc

def weightTwelvePairConstant : ℕ := 46176 ^ 3 + 7749120 ^ 2

def translateCountConstant (C : ℕ) : ℕ := 2 * (Nat.log 2 C + 1) + 90

def explicitPeriodMultiplierConstant : ℕ := 60 * (16 * translateCountConstant weightTwelvePairConstant)

def degreeBoundConstant (c : ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ := 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1)

def explicitDegreeBoundConstant : ℕ → ℕ := degreeBoundConstant explicitPeriodMultiplierConstant explicitPeterssonConstant

def DivisorCountBoundWithConstant (C : ℕ → ℕ) : Prop :=
  ∀ n m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def CuspFormStripBoundWithConstant (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → hasIntegralQCoefficients f a → satisfiesDivisorSqrtBound a →
    ∀ Y : ℝ, 0 < Y → squareNormIntegral f (truncatedVerticalStrip 1 Y) ≤ ENNReal.ofReal (C n * Y ^ (-1 - 1 / ((n : ℝ) + 1)))

def PeterssonBoundWithConstant (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → hasIntegralQCoefficients f a → satisfiesDivisorSqrtBound a →
    peterssonNormSquared f ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))

def BoundedWeightTwelvePair (C : ℕ) : Prop :=
  ∃ (u : Fin 2 → ℂ → ℂ) (b : Fin 2 → ℕ → ℤ),
    (∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ => (b i n : ℂ) * q ^ n) (u i q)) ∧
    (∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), u i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * u i (Function.Periodic.qParam 1 τ)) ∧
    (∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖u i q‖ ≤ C / Y ^ 12) ∧
    ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * u 0 q ^ (k : ℕ) * u 1 q ^ (D - k) = 0}.Countable

def SingleTranslateCountBound (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → hasIntegralMeromorphicQExpansion w →
    (∀ τ : ℍ, w (lowerUnipotent3 M • τ) = w τ) → ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)),
      ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
        (m : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def PairedTranslateCountBound (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w w' : ℍ → ℂ), 1 ≤ M → hasIntegralMeromorphicQExpansion w → hasIntegralMeromorphicQExpansion w' →
    (∀ τ : ℍ, w (lowerUnipotent3 M • τ) = w τ) → (∀ τ : ℍ, w' (lowerUnipotent3 M • τ) = w' τ) →
    ∀ (ι : Type) [Fintype ι] (γ : ι → SL(2, ℤ)),
      (∀ i j, i ≠ j → {τ : ℍ | w (γ i • τ) = w (γ j • τ) ∧ w' (γ i • τ) = w' (γ j • τ)}.Countable) →
        (Fintype.card ι : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def GammaOnePeriodClassBound (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M N : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → IsCompatiblePeriodPair (W.map (Int.castRingHom ℂ)) L → 1 ≤ N → M ∣ N →
    satisfiesWeierstrassRecurrence W a → hasIntegralQCoefficients f a → ∀ (t : ℕ) (δ : Fin t → SL(2, ℤ)), (∀ i, δ i ∈ Gamma1 N) →
      (∀ i j, eichlerIntegral a (δ i • I) - eichlerIntegral a (δ j • I) ∈ L.lattice → i = j) →
        (t : ℝ) ≤ C * log (2 * N)

def GammaZeroPeriodMultiplierBound (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → IsCompatiblePeriodPair (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    satisfiesWeierstrassRecurrence W a → hasIntegralQCoefficients f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ hasScaledLatticePeriods (Gamma0 M) a c L

def InvariantWeightedDegreeBound (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    isCompatibleModularCurveData W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ hasScaledLatticePeriods (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        eichlerFiberDegree (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) *
          invariantSize (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def LevelOnlyDegreeBound (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    isCompatibleModularCurveData W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ hasScaledLatticePeriods (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        eichlerFiberDegree (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

def ExplicitDivisorCountBound3 : Prop := DivisorCountBoundWithConstant doubleSuccPowTwoPowSucc

def StripBoundOfDivisorCount : Prop :=
  ∀ C : ℕ → ℕ, StripParsevalFormula → DivisorCountBoundWithConstant C → CuspFormStripBoundWithConstant (stripBoundConstant C)

def PeterssonBoundOfStripAndTail : Prop :=
  ∀ S C : ℕ → ℕ, CuspFormStripBoundWithConstant S → CuspFormNormCosetDecompositionAndBound → TruncatedMassStripBound → DivisorCountBoundWithConstant C →
    PeterssonBoundWithConstant (peterssonBoundConstant S C)

def ExplicitWeightTwelvePair : Prop := BoundedWeightTwelvePair weightTwelvePairConstant

def TranslateCountOfLogInequalities : Prop :=
  ∀ C₁ : ℕ, 1 ≤ C₁ → ∀ (M m : ℕ) (Y A₀ A₁ : ℝ), 1 ≤ M →
    1 / (8 * (M : ℝ) ^ 2) ≤ Y → Y ≤ 1 / (4 * (M : ℝ) ^ 2) →
    (∀ D : ℕ, 1 ≤ D → 2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      A₀ + D * (2 * log (C₁ / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + A₁ * log (D + 1)) →
    (m : ℝ) ≤ translateCountConstant C₁ * (M : ℝ) ^ 2 * log (2 * M)

def SingleTranslateBoundOfDiskEstimates : Prop :=
  ∀ C : ℕ, 1 ≤ C → CircleBoundOfModularDomination → IntegralSeriesRelationBound → BoundedWeightTwelvePair C → MeromorphicDiskEstimate →
    TranslateBoundOfPolynomialRelation → TranslateCountOfLogInequalities → SingleTranslateCountBound (translateCountConstant C)

def PairedTranslateBoundOfSingle : Prop := ∀ C : ℕ, SingleTranslateCountBound C → PairedTranslateCountBound C

def PeriodClassBoundOfPairedTranslates : Prop :=
  ∀ C : ℕ, PairedTranslateCountBound C → GammaOneSeparatingFunctionExists → GammaOneCosetLowerBound → ReciprocalYTranslationProperties → eichlerNegInverseYIntegralExpansion →
    EichlerPeriodStatement → GammaOnePeriodClassBound (16 * C)

def PeriodMultiplierOfPeriodClassBound : Prop :=
  ∀ C : ℕ, GammaOnePeriodClassBound C → boundedGammaZeroPeriodTransfer → EichlerPeriodStatement → GammaZeroPeriodMultiplierBound (60 * C)

def DegreeBoundOfPeriodsAndPetersson : Prop :=
  ∀ (c : ℕ) (P : ℕ → ℕ), WeierstrassLFunction → WeierstrassCoefficientBound → GammaZeroPeriodMultiplierBound c → fiberDegreeCovolumeBound →
    PeterssonBoundWithConstant P → PeriodCovolumeLowerBound → InvariantWeightedDegreeBound (degreeBoundConstant c P)

end ArithmeticResults
