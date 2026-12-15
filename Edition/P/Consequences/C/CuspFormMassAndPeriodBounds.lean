/- Reading edition
Defines conditional estimates for weight two cusp form integrals, period fiber counts, and
level divisibility using strip integrals, lattice averaging, and modular trace identities.
-/

module
public import P.Consequences.E.EichlerPeriodsAndModularDegreeBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

noncomputable def squareNormIntegral (g : ℍ → ℂ) (s : Set ℍ) : ℝ≥0∞ :=
  ∫⁻ z in ((↑) : ℍ → ℂ) '' s, ‖g (ofComplex z)‖ₑ ^ 2

def truncatedVerticalStrip (h Y : ℝ) : Set ℍ := {τ | 0 ≤ τ.re ∧ τ.re < h ∧ Y ≤ τ.im}

def SlashIntegralChangeOfVariables : Prop :=
  ∀ (g : ℍ → ℂ) (γ : SL(2, ℤ)) (s : Set ℍ), MeasurableSet (((↑) : ℍ → ℂ) '' s) →
    squareNormIntegral (g ∣[(2 : ℤ)] γ) s = squareNormIntegral g ((fun τ => γ • τ) '' s)

def StripParsevalFormula : Prop :=
  ∀ (g : ℍ → ℂ) (h Y : ℝ) (b : ℕ → ℂ), 0 < h → 0 < Y → b 0 = 0 →
    (∀ τ : ℍ, HasSum (fun n : ℕ => b n * Function.Periodic.qParam h τ ^ n) (g τ)) →
      squareNormIntegral g (truncatedVerticalStrip h Y) =
        ∑' n : ℕ, ENNReal.ofReal (h ^ 2 * ‖b n‖ ^ 2 * exp (-4 * π * n * Y / h) / (4 * π * n)) ∧
      squareNormIntegral g (truncatedVerticalStrip h Y) ≠ ⊤

def CuspFormStripIntegralPowerBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    hasIntegralQCoefficients f a → satisfiesDivisorSqrtBound a → ∀ Y : ℝ, 0 < Y →
      squareNormIntegral f (truncatedVerticalStrip 1 Y) ≤ ENNReal.ofReal (C * Y ^ (-1 - δ))

def StripInterpolationOfParseval : Prop := StripParsevalFormula → DivisorCountPowerBound → CuspFormStripIntegralPowerBound

def CuspFormNormCosetDecompositionAndBound : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    ENNReal.ofReal (peterssonNormSquared f) =
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ∧
    ENNReal.ofReal (peterssonNormSquared f) ≤ 2 * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M})

def TailContractionOfStripFormula : Prop := StripParsevalFormula → SlashIntegralChangeOfVariables → CuspFormNormCosetDecompositionAndBound

def ShortLatticeVectorsInResidueClass : Prop :=
  ∀ (M : ℕ) (τ : ℍ) (c₀ d₀ : ℤ), 1 ≤ M → 1 / 2 ≤ τ.im → τ.im ≤ 2 * M →
    ∃ s : Finset (ℤ × ℤ), 2 * M ≤ s.card ∧ ∀ v ∈ s, v ≠ 0 ∧ v.1 ≡ c₀ [ZMOD M] ∧ v.2 ≡ d₀ [ZMOD M] ∧
      ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im

def DistinctBottomRowStripBound : Prop :=
  ∀ (g : ℍ → ℂ) (Y : ℝ) (s : Set SL(2, ℤ)), Continuous g → (∀ τ : ℍ, g (ModularGroup.T • τ) = g τ) →
    (∀ γ ∈ s, ∀ γ' ∈ s, γ 1 = γ' 1 → γ = γ') →
      ∑' γ : s, squareNormIntegral (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
        (ModularGroup.fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ 2 * squareNormIntegral g (truncatedVerticalStrip 1 Y)

def StripBoundOfChangeOfVariables : Prop := SlashIntegralChangeOfVariables → DistinctBottomRowStripBound

def TruncatedMassStripBound : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    (M.totient * (2 * M) : ℝ≥0∞) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) ≤
      2 * ∑' k : ℕ, squareNormIntegral f (truncatedVerticalStrip 1 (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)))

def ShortVectorBoundImpliesIntegralEstimate : Prop := ShortLatticeVectorsInResidueClass → DistinctBottomRowStripBound → TruncatedMassStripBound

def MassBoundOfStripEstimates : Prop := CuspFormStripIntegralPowerBound → CuspFormNormCosetDecompositionAndBound → TruncatedMassStripBound → DivisorCountPowerBound → peterssonNormBoundOfCoefficients

def hasDistinctPeriodPreimages (M : ℕ) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ) (w : ℂ) : Prop :=
  ∃ τ : Fin k → ℍ, (∀ i, c * eichlerIntegral a (τ i) - w ∈ L.lattice) ∧
    ∀ i j, ∀ γ ∈ Gamma0 M, γ • τ i = τ j → i = j

def PeriodMultiplicityOpenness : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → hasIntegralQCoefficients f a → IsOpen {w | hasDistinctPeriodPreimages M a c L k w}

def MultiplicityOpennessOfEichler : Prop := EichlerPeriodStatement → PeriodMultiplicityOpenness

def PeriodMultiplicityCountableBoundary : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → hasIntegralQCoefficients f a → hasScaledLatticePeriods (Gamma0 M) a c L → ∃ B : Set ℂ, B.Countable ∧
      ∀ k : ℕ, closure {w | hasDistinctPeriodPreimages M a c L k w} ⊆ B ∪ {w | hasDistinctPeriodPreimages M a c L k w}

def MultiplicityBoundaryOfEichler : Prop := EichlerPeriodStatement → PeriodMultiplicityCountableBoundary

def HolomorphicFiberAreaFormula : Prop :=
  ∀ (g : ℂ → ℂ) (U s : Set ℂ), IsOpen U → DifferentiableOn ℂ g U → s ⊆ U → MeasurableSet s →
    {z ∈ U | deriv g z = 0}.Countable →
      AEMeasurable (fun w : ℂ => ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞)) ∧
      ∫⁻ w : ℂ, ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞) = ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2

def LatticePeriodizationIntegralBounds : Prop :=
  ∀ (L : PeriodPair) (n : ℂ → ℝ≥0∞) (k : ℝ≥0∞), AEMeasurable n →
    ((∀ᵐ w : ℂ, k ≤ ∑' l : L.lattice, n (w + l)) → k * ENNReal.ofReal (periodCovolume L) ≤ ∫⁻ w, n w) ∧
    ((∀ᵐ w : ℂ, ∑' l : L.lattice, n (w + l) ≤ k) → ∫⁻ w, n w ≤ k * ENNReal.ofReal (periodCovolume L)) ∧
    0 < periodCovolume L

def PeriodDegreeBoundOfAreaFormula : Prop :=
  EichlerPeriodStatement → PeriodMultiplicityOpenness → PeriodMultiplicityCountableBoundary → HolomorphicFiberAreaFormula → LatticePeriodizationIntegralBounds → CuspFormNormCosetDecompositionAndBound → fiberDegreeCovolumeBound

def PeriodEstimateOfDegreeBound : Prop :=
  EichlerPeriodStatement → HolomorphicFiberAreaFormula → LatticePeriodizationIntegralBounds → CuspFormNormCosetDecompositionAndBound → fiberDegreeCovolumeBound → fiberDegreeCovolumeIdentity

def PrimeLevelTraceInvariance : Prop :=
  ∀ (N p : ℕ) (g : ℍ → ℂ) (β : SL(2, ℤ)), p.Prime → β 0 0 = 1 → β 1 0 = -N → (p : ℤ) ∣ β 1 1 →
    (∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) → ∀ γ ∈ Gamma0 N,
      (g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)) ∣[(2 : ℤ)] γ =
        g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)

def PrimeDividesLevelOfRecurrence : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (e : ℤ), p.Prime → hasIntegralQCoefficients f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = e * a n) → p ∣ M

def LevelDivisibilityOfTrace : Prop := PrimeLevelTraceInvariance → PrimeDividesLevelOfRecurrence

def PrimeSquareDividesLevelOfVanishing : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), p.Prime → hasIntegralQCoefficients f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = 0) → p ^ 2 ∣ M

def SquareDivisibilityOfTrace : Prop := PrimeLevelTraceInvariance → PrimeDividesLevelOfRecurrence → PrimeSquareDividesLevelOfVanishing

def LevelCriterionOfPrimeBounds : Prop := primeTraceReductionBounds → PrimeDividesLevelOfRecurrence → PrimeSquareDividesLevelOfVanishing → weightedRadicalDividesLevel

def PrimePowerCosetPermutation : Prop :=
  ∀ (N p k : ℕ), p.Prime → p ∣ N → ∀ γ ∈ Gamma0 N, ∃ (ρ : Equiv.Perm (Fin (p ^ k)))
    (δ : Fin (p ^ k) → SL(2, ℤ)), ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (p : ℤ) ^ k] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (p : ℤ) ^ k]

def PeriodReductionOfCosetPermutation : Prop := EichlerPeriodStatement → PrimePowerCosetPermutation → primeTraceReductionBounds → boundedGammaZeroPeriodTransfer

end ArithmeticResults
