/- Reading edition
Defines successive approximation errors and scale constraints, then selects integer
parameters and four auxiliary scales satisfying the required bounds for sufficiently large
x. Names that state false mathematics and cannot be renamed in this module alone:
`indexType2` is the first of the four real scales, not an index type, and `upperScale`
is the second scale, with two scales above it. `ninthRootIterationError` is
`T ^ (-((1 / 3 : ℝ) ^ 9))`, not a ninth root. `hZeroMem2` and `hEqS` are real error
quantities, not a membership statement or an equality. Among the constraint fields,
`hSymm` states `n * Real.log Y ≤ Θ` with no symmetry, `hPowLeH` states `1 ≤ h` with
no power, `hHalfLeR` states `1 ≤ r` with no half, `alphaSizeBound` bounds the first
scale with no alpha, and `hXFirstPos` is the scale package for the fourth scale.
-/

module
public import Mathlib
public import P.Zeta.T.TotalIterationMultiplicity
public import P.Zeta.I.IterationBasicParameterEstimates
public import P.Zeta.F.FourStageScaleConditions
public import P.Zeta.I.IterationMultiplicityRequirements
public import P.Zeta.D.DyadicApproximationCapacity
public import P.Zeta.D.DyadicModulusSeparation
public import P.Zeta.I.IterationRepetitionAndErrorBounds
public import P.Zeta.I.IterationWeightedSizeEstimates
public import P.Zeta.I.IterationThresholdAndCostBounds
public import P.Zeta.I.IterationOffsetDecay
public import P.Zeta.I.IterationErrorAbsorption

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation

def ninthRootIterationError (T : ℝ) : ℝ := T ^ (-((1 / 3 : ℝ) ^ 9))

structure ScaleBounds6 (c : ℕ) (Θ T h Y η : ℝ) (n M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  hSymm : n * Real.log Y ≤ Θ
  hT : Real.log (h * T) ≤ Θ
  hEtaPos7 : 0 < η
  scaleEta_pos_le_one : η ≤ 1 / 10000
  hNBound5 : 2 ≤ n

def errorBound6 (N₀ κ : ℕ) (T o : ℝ) : ℝ := Real.sqrt (N₀ * κ) * o + T ^ (-(9 / 10 : ℝ))

def errorTerm16 (C : ℝ) (r N₀ κ : ℕ) (T o : ℝ) : ℝ := C * r ^ 2 * errorBound6 N₀ κ T o + T ^ (-(9 / 10 : ℝ))

def hZeroMem2 (C : ℝ) (r N₀ κ N' : ℕ) (T o : ℝ) : ℝ :=
  Real.sqrt N' * (errorTerm16 C r N₀ κ T o + 2 * T ^ (-(9 / 10 : ℝ)))

def intermediateError (C A : ℝ) (r N₀ κ : ℕ) (upperScale T o ε : ℝ) : ℝ :=
  C * (C * ε + ninthRootIterationError T) + C * r ^ 2 * errorBound6 N₀ κ T o + upperScale ^ (-A)

def hEqS (C A : ℝ) (r N₀ κ : ℕ) (upperScale T o ε : ℝ) : ℝ := C * (intermediateError C A r N₀ κ upperScale T o ε + ninthRootIterationError T)

def finalError (C A : ℝ) (r N₀ κ : ℕ) (upperScale T o δ : ℝ) : ℝ :=
  C * (C * (C * δ + ninthRootIterationError T) + C * r ^ 2 * errorBound6 N₀ κ T o + upperScale ^ (-A) + ninthRootIterationError T)

def finalBlockError (C A₁ : ℝ) (r N₀ κ : ℕ) (x T o : ℝ) : ℝ :=
  C * (C * r ^ 3 * Real.sqrt (x ^ (-A₁)) + C * r ^ 2 * errorBound6 N₀ κ T o + ninthRootIterationError T + C / T + ninthRootIterationError T)

def X₁ (C : ℝ) (n m r side : ℕ) (E ε : ℝ) : ℝ :=
  C * ((m + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)

def sizeBase (C : ℝ) (n : ℕ) (X : ℝ) : ℝ := C * (X + n ^ 2)

structure StageParameterBounds (C fixedBound A A₁ cp : ℝ) (c : ℕ) (x η : ℝ) (n m r L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ)
    (k₀ : ℤ) (indexType2 upperScale xThird xFinal T h Y E ρ o ε U δ : ℝ) : Prop where
  oneLeX : 1 ≤ x
  hundred_le_T : 100 ≤ T
  hPowLeH : 1 ≤ h
  clog : c * Real.log (h * T) ≤ n / 100
  hThirdScale : c * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20
  hHalfLeR : 1 ≤ r
  hRLtM : r < m
  hCpMLe : cp * m ≤ 3 * r
  mLeN : m ≤ n
  hKeyLower : x ^ (-A₁) ≤ 1 / 10
  hKeyEq : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊
  hKZeroNonpos : k₀ ≤ 0
  hOneLeN10 : 1 ≤ N₀
  hIdxGtOne : ScaleBounds6 c indexType2 T h Y η n (L * (m + 1))
  alphaSizeBound : indexType2 ^ 25 ≤ (N₀ * κ : ℕ)
  hNLeTwoTheta : ((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  hAdmissibleFirst : side * Real.log 2 ≤ indexType2
  hAdmissibleSecond : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ side
  hAdmissibleThird : η ≤ (side * Real.log 2) ^ (-3 : ℝ)
  hMainBound8 : ((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4
  hRhoLeIdx : ρ ≤ indexType2
  epsBound : ε ≤ 1 / 4
  scaled_neg_pow_le_neg_pow : o ≤ T ^ (-(6 / 10 : ℝ))
  hULower8 : T ^ (1 / 1000 : ℝ) / 10 ≤ U
  hULe6 : U ≤ T ^ (1 / 1000 : ℝ) / 2
  hXSecondPos : ScaleBounds6 c upperScale T h Y η n (L * (r + 1) * N₀ * κ)
  hSecondScale : C ≤ upperScale
  hKeyUpper : (x ^ (-A₁))⁻¹ ≤ upperScale
  side_eq : side ≤ eq' + 4 * n
  hSideFirst : (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side
  hSideSecond : side * Real.log 2 ≤ upperScale
  hSideThird : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ eq'
  hEOneEq : (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq'
  hSideFifth : (C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁
  hSideLast : Y ^ n * (h * T) ^ c ≤ 2 ^ e₁
  R₁ : indexType2 ^ C * (N₀ * κ : ℕ) ≤ upperScale
  D₁ : h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T
  hEpsilonEstimate : errorBound6 N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))
  hDeltaEstimate2 : C * ε + ninthRootIterationError T ≤ 1
  hSumEstimate6 : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T
  hXThirdGtOne : ScaleBounds6 c xThird T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))
  hNPrimeAux : Real.exp (-(k₀ * η)) ≤ xThird
  hRpowLeNPrime : xThird ^ (25 * C) ≤ N'
  N'_le : (N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  hRFirst : (2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq'
  hRSecond : (2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq'
  hRThird : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁
  hRFourth : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂
  hRFifth : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁'
  hRSixth : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃
  hRSeventh : eq' ≤ eq₂ + n
  hREighth : eq' * Real.log 2 ≤ xThird
  hRLast : η ≤ (eq' * Real.log 2) ^ (-3 : ℝ)
  R₂ : upperScale ^ C ≤ xThird
  D₂ : (N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * (r + 1)) * sizeBase C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2
  hTPowEstimate : errorTerm16 C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2
  hCoordLe2 : intermediateError C A r N₀ κ upperScale T o ε ≤ 1 / 4
  hSecondPowEstimate : intermediateError C A r N₀ κ upperScale T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2
  hHeightAux5 : T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T
  hRatioBound6 : (120 : ℝ) ≤ T ^ (1 / 100 : ℝ)
  hXFirstPos : ScaleBounds6 c xFinal T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))
  hShiftBound2 : Real.exp (-(k₀ * η)) ≤ xFinal
  hShiftFirst : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂
  hShiftSecond : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃
  hShiftLast : eq₂ * Real.log 2 ≤ xFinal
  R₃ : xThird ^ C * N' ≤ xFinal
  D₃ : h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * sizeBase C n (sizeBase C n (X₁ C n m r side E ε)) ≤ h * T
  hPairFirst : (10 * (xThird ^ C * N') + xFinal ^ C) ^ 2 ≤ N''
  hPairSecond : (N'' : ℝ) ≤ T
  hCastEstimate : (N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * sizeBase C n (sizeBase C n (X₁ C n m r side E ε)) + T ^ c)) ≤
      h * T ^ 2 / 10 ^ 9
  hEpsilonSumBound : hZeroMem2 C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))
  hDeltaSumBound2 : hEqS C A r N₀ κ upperScale T o ε ≤ 1
  hUAddLogLeUS : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T
  hThirdSumBound : C * N' * (100 + xThird ^ C) ≤ T ^ (1 / 100 : ℝ)
  hLeftFactorLe : C * (sizeBase C n (sizeBase C n (X₁ C n m r side E ε)) + 1) ≤ fixedBound * (E + n ^ 2)
  hCardFactorLe : C * Real.sqrt (r + 1) * Real.log T ≤ x
  hSupportFinite : 10 * Real.sqrt N'' * (hZeroMem2 C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))
  hCoeffLe4 : C ^ 2 * (r + 1) ≤ fixedBound * r
  hFinalAux2 : U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T
  hFinalFirst : 10 * finalError C A r N₀ κ upperScale T o δ + ninthRootIterationError T ≤ fixedBound * δ + x ^ (-(A₁ / 3))
  hFinalSecond : C * finalBlockError C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + ninthRootIterationError T ≤ x ^ (-(A₁ / 3))
  hFinalThird : N'' * (10 * (C * N' * (100 + xThird ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)
  hFinalFourth : 10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))
  hSqrtFactorLe : 10 * hEqS C A r N₀ κ upperScale T o ε + ninthRootIterationError T ≤ fixedBound * ε + x ^ (-(A₁ / 3))

theorem ScaleBounds6.of_stronger_scale_bounds {c : ℕ} {Θ T h Y η : ℝ} {n M : ℕ} (hS : ParameterBounds7.ScaleBounds6 c Θ T h Y η n M) :
    ScaleBounds6 c Θ T h Y η n M :=
  ⟨hS.ge, hS.pow_le, hS.names, hS.eta, hS.hSymm, hS.hT, hS.hEtaPos7, hS.scaleEta_pos_le_one, hS.hNBound5⟩

theorem exists_stage_parameters : ∀ C : ℝ, 1 ≤ C → ∀ cp : ℝ, 0 < cp → ∃ fixedBound : ℝ, 1 ≤ fixedBound ∧
    ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∀ c₀ : ℕ, ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧ ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(4 : ℝ)) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ x ^ a → ∀ side : ℕ, n * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 →
    ∃ (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (indexType2 upperScale xThird xFinal : ℝ),
      1 ≤ N₀ * κ * N' * N'' ∧ ((N₀ * κ * N' * N'' : ℕ) : ℝ) ≤ x ^ a' ∧ e₃ ≤ eq₂ ∧ eq₂ ≤ side ∧
      (side : ℝ) - eq₂ ≤ fixedBound * n ∧ (eq₂ : ℝ) - e₃ ≤ fixedBound * n ∧
    ∀ T h Y E ρ o ε U δ : ℝ, x ^ c ≤ T → T ^ c ≤ h → c * Real.log (h * T) ≤ B * Real.log x →
      Real.log Y ≤ B * Real.log x → 1 ≤ Y → 0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      0 ≤ o → o ≤ T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-(2 : ℝ)) → 0 ≤ δ →
      T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ T ^ (1 / 1000 : ℝ) / 2 →
      StageParameterBounds C fixedBound (A₁ + 4) A₁ cp c₀ x η n m ⌊cp * m / 2⌋₊ L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
        ⌊Real.log (x ^ (-A₁)) / η⌋ indexType2 upperScale xThird xFinal T h Y E ρ o ε U δ := by
  intro C hC cp hcp
  have hLogTwoCeilMarginNonneg : (0 : ℝ) ≤ ParameterBounds7.logTwoCeilMargin C := Nat.cast_nonneg _
  have hScaledCFourthNonneg : 0 ≤ 100 * C ^ 4 * (1 + 1 / cp) := by positivity
  refine ⟨ParameterBounds7.squareSite2 C cp, by unfold ParameterBounds7.squareSite2; linarith, ?_⟩
  intro ϑ A₁ hTheta hA₁ c₀ a
  obtain ⟨cMain, hMainSpec⟩ := ParameterBounds7.iteration_basic_parameter_bounds C cp ϑ A₁ a c₀
  obtain ⟨cAuxA, hAuxA⟩ := ParameterBounds7.iteration_four_scale_conditions C cp ϑ A₁ a c₀
  obtain ⟨cAuxB, hAuxB⟩ := ParameterBounds7.iteration_multiplicity_bounds C cp ϑ A₁ a c₀
  obtain ⟨cAuxC, hAuxC⟩ := ParameterBounds7.iteration_dyadic_capacity_bounds C cp ϑ A₁ a c₀
  obtain ⟨cAuxD, hAuxD⟩ := ParameterBounds7.iteration_dyadic_modulus_bounds C cp ϑ A₁ a c₀
  obtain ⟨cAuxE, hAuxE⟩ := ParameterBounds7.iteration_repetition_error_bounds C cp ϑ A₁ a c₀
  obtain ⟨cAuxF, hAuxF⟩ := ParameterBounds7.iteration_weighted_size_bounds C cp ϑ A₁ a c₀
  obtain ⟨cBalance, hBalanceSpec⟩ := ParameterBounds7.iteration_threshold_and_cost_bounds C cp ϑ A₁ a c₀
  obtain ⟨cAuxG, hAuxG⟩ := ParameterBounds7.iteration_offset_decay_bounds C cp ϑ A₁ a c₀
  obtain ⟨cAuxH, hAuxH⟩ := ParameterBounds7.iteration_error_absorption C cp ϑ A₁ a c₀
  obtain ⟨thresholdBase, hBaseAtThreshold⟩ := ParameterBounds7.total_multiplicity_bounds C cp ϑ A₁ a
  refine ⟨ParameterBounds7.totalScaleExponent C A₁ a, c₀ + cMain + cAuxA + cAuxB + cAuxC + cAuxD + cAuxE + cAuxF + cBalance + cAuxG + cAuxH, by omega, ?_⟩
  intro B
  obtain ⟨thresholdMain, hMainAtThreshold⟩ := hMainSpec (c₀ + cMain + cAuxA + cAuxB + cAuxC + cAuxD + cAuxE + cAuxF + cBalance + cAuxG + cAuxH) (by omega) B
  obtain ⟨thresholdAuxA, hAuxAAtThreshold⟩ := hAuxA (c₀ + cMain + cAuxA + cAuxB + cAuxC + cAuxD + cAuxE + cAuxF + cBalance + cAuxG + cAuxH) (by omega) B
  obtain ⟨thresholdAuxB, hAuxBAtThreshold⟩ := hAuxB (c₀ + cMain + cAuxA + cAuxB + cAuxC + cAuxD + cAuxE + cAuxF + cBalance + cAuxG + cAuxH) (by omega) B
  obtain ⟨thresholdAuxC, hAuxCAtThreshold⟩ := hAuxC (c₀ + cMain + cAuxA + cAuxB + cAuxC + cAuxD + cAuxE + cAuxF + cBalance + cAuxG + cAuxH) (by omega) B
  obtain ⟨thresholdAuxD, hAuxDAtThreshold⟩ := hAuxD (c₀ + cMain + cAuxA + cAuxB + cAuxC + cAuxD + cAuxE + cAuxF + cBalance + cAuxG + cAuxH) (by omega) B
  obtain ⟨thresholdAuxE, hAuxEAtThreshold⟩ := hAuxE (c₀ + cMain + cAuxA + cAuxB + cAuxC + cAuxD + cAuxE + cAuxF + cBalance + cAuxG + cAuxH) (by omega) B
  obtain ⟨thresholdAuxF, hAuxFAtThreshold⟩ := hAuxF (c₀ + cMain + cAuxA + cAuxB + cAuxC + cAuxD + cAuxE + cAuxF + cBalance + cAuxG + cAuxH) (by omega) B
  obtain ⟨thresholdBalance, hBalanceAtThreshold⟩ := hBalanceSpec (c₀ + cMain + cAuxA + cAuxB + cAuxC + cAuxD + cAuxE + cAuxF + cBalance + cAuxG + cAuxH) (by omega) B
  obtain ⟨thresholdAuxG, hAuxGAtThreshold⟩ := hAuxG (c₀ + cMain + cAuxA + cAuxB + cAuxC + cAuxD + cAuxE + cAuxF + cBalance + cAuxG + cAuxH) (by omega) B
  obtain ⟨thresholdAuxH, hAuxHAtThreshold⟩ := hAuxH (c₀ + cMain + cAuxA + cAuxB + cAuxC + cAuxD + cAuxE + cAuxF + cBalance + cAuxG + cAuxH) (by omega) B
  refine ⟨1 + |thresholdBase| + |thresholdMain| + |thresholdAuxA| + |thresholdAuxB| + |thresholdAuxC| + |thresholdAuxD| + |thresholdAuxE| + |thresholdAuxF| + |thresholdBalance| + |thresholdAuxG| + |thresholdAuxH|, ?_, ?_⟩
  · linarith [abs_nonneg thresholdBase, abs_nonneg thresholdMain, abs_nonneg thresholdAuxA, abs_nonneg thresholdAuxB, abs_nonneg thresholdAuxC, abs_nonneg thresholdAuxD, abs_nonneg thresholdAuxE, abs_nonneg thresholdAuxF, abs_nonneg thresholdBalance, abs_nonneg thresholdAuxG, abs_nonneg thresholdAuxH]
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m hm₁ hm₂ L hL₁ hL₂ side hs₁ hs₂
  have habs : ∀ y : ℝ, 0 ≤ |y| := fun y => abs_nonneg y
  have hx' : 1 + |thresholdBase| + |thresholdMain| + |thresholdAuxA| + |thresholdAuxB| + |thresholdAuxC| + |thresholdAuxD| + |thresholdAuxE| + |thresholdAuxF| + |thresholdBalance| + |thresholdAuxG| + |thresholdAuxH| ≤ x := hx
  have hx1 : 1 ≤ x := by linarith [habs thresholdBase, habs thresholdMain, habs thresholdAuxA, habs thresholdAuxB, habs thresholdAuxC, habs thresholdAuxD, habs thresholdAuxE, habs thresholdAuxF, habs thresholdBalance, habs thresholdAuxG, habs thresholdAuxH]
  have H0 : ParameterBounds7.IterationInputBounds C cp ϑ A₁ a x η n m L side :=
    ⟨hC, hcp, hTheta, hA₁, hx1, hη₁, hη₂, hn₁, hn₂, hm₁, hm₂, hL₁, hL₂, hs₁, hs₂⟩
  obtain ⟨hP1, hP2⟩ := hBaseAtThreshold x (by linarith [le_abs_self thresholdBase, habs thresholdBase, habs thresholdMain, habs thresholdAuxA, habs thresholdAuxB, habs thresholdAuxC, habs thresholdAuxD, habs thresholdAuxE, habs thresholdAuxF, habs thresholdBalance, habs thresholdAuxG, habs thresholdAuxH]) η n m L side H0
  refine ⟨ParameterBounds7.firstScaleCeilPower a x, ParameterBounds7.inverseErrorCeilSquare A₁ x, ParameterBounds7.thirdScaleCeilPower C A₁ a x, ParameterBounds7.combinedScaleCeilSquare C A₁ a x, side - 4 * n,
    side - 4 * n - ParameterBounds7.logTwoCeilMargin C * n, side - 4 * n - ParameterBounds7.logTwoCeilMargin C * n - n, side - 4 * n - n,
    side - 4 * n - ParameterBounds7.logTwoCeilMargin C * n - n - n, ParameterBounds7.xFirst2 a x, ParameterBounds7.xSecond3 C A₁ a x, ParameterBounds7.xThird3 C A₁ a x,
    ParameterBounds7.xFinal2 C A₁ a x, hP1, hP2, ?_, ?_, ?_, ?_, ?_⟩
  · generalize ParameterBounds7.logTwoCeilMargin C * n = k
    omega
  · omega
  · have hle : side ≤ side - 4 * n - n + 5 * n := by omega
    have hle' : (side : ℝ) ≤ ((side - 4 * n - n : ℕ) : ℝ) + 5 * n := by exact_mod_cast hle
    have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (5 : ℝ) ≤ ParameterBounds7.squareSite2 C cp := by unfold ParameterBounds7.squareSite2; linarith
    nlinarith
  · have hle : side - 4 * n - n ≤ side - 4 * n - ParameterBounds7.logTwoCeilMargin C * n - n - n + (ParameterBounds7.logTwoCeilMargin C * n + n) := by
      generalize ParameterBounds7.logTwoCeilMargin C * n = k
      omega
    have hle' : ((side - 4 * n - n : ℕ) : ℝ) ≤ ((side - 4 * n - ParameterBounds7.logTwoCeilMargin C * n - n - n : ℕ) : ℝ) +
        (ParameterBounds7.logTwoCeilMargin C * n + n) := by exact_mod_cast hle
    have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (ParameterBounds7.logTwoCeilMargin C : ℝ) + 1 ≤ ParameterBounds7.squareSite2 C cp := by unfold ParameterBounds7.squareSite2; linarith
    nlinarith
  intro T h Y E ρ o ε U δ hT hh hMulT hY hYSpec hEZero hE hρ hONonneg ho hε₀ hε hδ hU₁ hU₂
  have W : ParameterBounds7.ParameterIdentities C cp A₁ a x η n m side (ParameterBounds7.squareSite2 C cp) (A₁ + 4) ⌊cp * m / 2⌋₊
      ⌊Real.log (x ^ (-A₁)) / η⌋ (ParameterBounds7.firstScaleCeilPower a x) (ParameterBounds7.inverseErrorCeilSquare A₁ x) (ParameterBounds7.thirdScaleCeilPower C A₁ a x)
      (ParameterBounds7.combinedScaleCeilSquare C A₁ a x) (side - 4 * n) (side - 4 * n - ParameterBounds7.logTwoCeilMargin C * n)
      (side - 4 * n - ParameterBounds7.logTwoCeilMargin C * n - n) (side - 4 * n - n) (side - 4 * n - ParameterBounds7.logTwoCeilMargin C * n - n - n)
      (ParameterBounds7.xFirst2 a x) (ParameterBounds7.xSecond3 C A₁ a x) (ParameterBounds7.xThird3 C A₁ a x) (ParameterBounds7.xFinal2 C A₁ a x) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hCombinedHypotheses : ParameterBounds7.AmbientScaleBounds (c₀ + cMain + cAuxA + cAuxB + cAuxC + cAuxD + cAuxE + cAuxF + cBalance + cAuxG + cAuxH) B x a n T h Y E ρ o ε U δ :=
    ⟨hT, hh, hMulT, hY, hYSpec, hEZero, hE, hρ, hONonneg, ho, hε₀, hε, hδ, hU₁, hU₂⟩
  have hle : ∀ y : ℝ, y ≤ 1 + |thresholdBase| + |thresholdMain| + |thresholdAuxA| + |thresholdAuxB| + |thresholdAuxC| + |thresholdAuxD| + |thresholdAuxE| + |thresholdAuxF| + |thresholdBalance| + |thresholdAuxG| + |thresholdAuxH| → y ≤ x := fun y hy => hy.trans hx'
  clear hx
  obtain ⟨hMainA, hMainB, hMainC, hMainD, hMainE, hMainF, hMainG, hMainH, hMainI, hMainJ, hMainK, hMainL, hMainM, hMainN, hMainO, hMainP, hMainQ, hMainR, hMainS, hMainT, hMainU, hMainV⟩ := hMainAtThreshold x (hle _ (by linarith [habs thresholdBase, habs thresholdMain, habs thresholdAuxA, habs thresholdAuxB, habs thresholdAuxC, habs thresholdAuxD, habs thresholdAuxE, habs thresholdAuxF, habs thresholdBalance, habs thresholdAuxG, habs thresholdAuxH, le_abs_self thresholdMain])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ hCombinedHypotheses
  obtain ⟨hAuxAA, hAuxAB, hAuxAC, hAuxAD⟩ := hAuxAAtThreshold x (hle _ (by linarith [habs thresholdBase, habs thresholdMain, habs thresholdAuxA, habs thresholdAuxB, habs thresholdAuxC, habs thresholdAuxD, habs thresholdAuxE, habs thresholdAuxF, habs thresholdBalance, habs thresholdAuxG, habs thresholdAuxH, le_abs_self thresholdAuxA])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ hCombinedHypotheses
  obtain ⟨hAuxBA, hAuxBB, hAuxBC, hAuxBD, hAuxBE, hAuxBF, hAuxBG, hAuxBH, hAuxBI, hAuxBJ, hAuxBK, hAuxBL, hAuxBM, hAuxBN⟩ := hAuxBAtThreshold x (hle _ (by linarith [habs thresholdBase, habs thresholdMain, habs thresholdAuxA, habs thresholdAuxB, habs thresholdAuxC, habs thresholdAuxD, habs thresholdAuxE, habs thresholdAuxF, habs thresholdBalance, habs thresholdAuxG, habs thresholdAuxH, le_abs_self thresholdAuxB])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ hCombinedHypotheses
  obtain ⟨hAuxCA, hAuxCB, hAuxCC, hAuxCD, hAuxCE, hAuxCF, hAuxCG, hAuxCH, hAuxCI⟩ := hAuxCAtThreshold x (hle _ (by linarith [habs thresholdBase, habs thresholdMain, habs thresholdAuxA, habs thresholdAuxB, habs thresholdAuxC, habs thresholdAuxD, habs thresholdAuxE, habs thresholdAuxF, habs thresholdBalance, habs thresholdAuxG, habs thresholdAuxH, le_abs_self thresholdAuxC])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ hCombinedHypotheses
  obtain ⟨hAuxDA, hAuxDB, hAuxDC, hAuxDD, hAuxDE, hAuxDF, hAuxDG, hAuxDH, hAuxDI⟩ := hAuxDAtThreshold x (hle _ (by linarith [habs thresholdBase, habs thresholdMain, habs thresholdAuxA, habs thresholdAuxB, habs thresholdAuxC, habs thresholdAuxD, habs thresholdAuxE, habs thresholdAuxF, habs thresholdBalance, habs thresholdAuxG, habs thresholdAuxH, le_abs_self thresholdAuxD])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ hCombinedHypotheses
  obtain ⟨hAuxEA, hNPrimeLe, hAuxEC, hAuxED, hAuxEE, hAuxEF, hAuxEG, hAuxEH⟩ := hAuxEAtThreshold x (hle _ (by linarith [habs thresholdBase, habs thresholdMain, habs thresholdAuxA, habs thresholdAuxB, habs thresholdAuxC, habs thresholdAuxD, habs thresholdAuxE, habs thresholdAuxF, habs thresholdBalance, habs thresholdAuxG, habs thresholdAuxH, le_abs_self thresholdAuxE])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ hCombinedHypotheses
  obtain ⟨hTripleFirst, hTripleMiddle, hTripleLast⟩ := hAuxFAtThreshold x (hle _ (by linarith [habs thresholdBase, habs thresholdMain, habs thresholdAuxA, habs thresholdAuxB, habs thresholdAuxC, habs thresholdAuxD, habs thresholdAuxE, habs thresholdAuxF, habs thresholdBalance, habs thresholdAuxG, habs thresholdAuxH, le_abs_self thresholdAuxF])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ hCombinedHypotheses
  obtain ⟨hFiveFirst, hFiveSecond, hUSLower, hFiveFourth, hFiveLast⟩ := hBalanceAtThreshold x (hle _ (by linarith [habs thresholdBase, habs thresholdMain, habs thresholdAuxA, habs thresholdAuxB, habs thresholdAuxC, habs thresholdAuxD, habs thresholdAuxE, habs thresholdAuxF, habs thresholdBalance, habs thresholdAuxG, habs thresholdAuxH, le_abs_self thresholdBalance])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ hCombinedHypotheses
  obtain ⟨hFourFirst, hFourSecond, hFourThird, hFourLast⟩ := hAuxGAtThreshold x (hle _ (by linarith [habs thresholdBase, habs thresholdMain, habs thresholdAuxA, habs thresholdAuxB, habs thresholdAuxC, habs thresholdAuxD, habs thresholdAuxE, habs thresholdAuxF, habs thresholdBalance, habs thresholdAuxG, habs thresholdAuxH, le_abs_self thresholdAuxG])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ hCombinedHypotheses
  obtain ⟨hSixFirst, hSixSecond, hSixThird, hSixFourth, hSixFifth, hSixLast⟩ := hAuxHAtThreshold x (hle _ (by linarith [habs thresholdBase, habs thresholdMain, habs thresholdAuxA, habs thresholdAuxB, habs thresholdAuxC, habs thresholdAuxD, habs thresholdAuxE, habs thresholdAuxF, habs thresholdBalance, habs thresholdAuxG, habs thresholdAuxH, le_abs_self thresholdAuxH])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ hCombinedHypotheses

  exact
    { oneLeX := hMainA
      hundred_le_T := hMainB
      hPowLeH := hMainC
      clog := hMainD
      hThirdScale := hMainE
      hHalfLeR := hMainF
      hRLtM := hMainG
      hCpMLe := hMainH
      mLeN := hMainI
      hKeyLower := hMainJ
      hKeyEq := hMainK
      hKZeroNonpos := hMainL
      hOneLeN10 := hMainM
      hIdxGtOne := ScaleBounds6.of_stronger_scale_bounds hAuxAA
      alphaSizeBound := hAuxBA
      hNLeTwoTheta := hAuxEA
      hAdmissibleFirst := hAuxBB
      hAdmissibleSecond := hAuxCA
      hAdmissibleThird := hAuxCB
      hMainBound8 := hAuxED
      hRhoLeIdx := hMainN
      epsBound := hMainO
      scaled_neg_pow_le_neg_pow := hMainP
      hULower8 := hMainQ
      hULe6 := hMainR
      hXSecondPos := ScaleBounds6.of_stronger_scale_bounds hAuxAB
      hSecondScale := hAuxBC
      hKeyUpper := hAuxBD
      side_eq := hAuxCC
      hSideFirst := hAuxCD
      hSideSecond := hAuxBE
      hSideThird := hAuxCE
      hEOneEq := hAuxCF
      hSideFifth := hAuxCG
      hSideLast := hAuxCH
      R₁ := hAuxBF
      D₁ := hAuxEE
      hEpsilonEstimate := hFourFirst
      hDeltaEstimate2 := hMainS
      hSumEstimate6 := hFiveFirst
      hXThirdGtOne := ScaleBounds6.of_stronger_scale_bounds hAuxAC
      hNPrimeAux := hAuxBG
      hRpowLeNPrime := hAuxBH
      N'_le := hNPrimeLe
      hRFirst := hAuxDA
      hRSecond := hAuxDB
      hRThird := hAuxDC
      hRFourth := hAuxDD
      hRFifth := hAuxDE
      hRSixth := hAuxDF
      hRSeventh := hAuxDG
      hREighth := hAuxBI
      hRLast := hAuxCI
      R₂ := hAuxBJ
      D₂ := hTripleFirst
      hTPowEstimate := hFourSecond
      hCoordLe2 := hSixFirst
      hSecondPowEstimate := hSixSecond
      hHeightAux5 := hFiveSecond
      hRatioBound6 := hMainT
      hXFirstPos := ScaleBounds6.of_stronger_scale_bounds hAuxAD
      hShiftBound2 := hAuxBK
      hShiftFirst := hAuxDH
      hShiftSecond := hAuxDI
      hShiftLast := hAuxBL
      R₃ := hAuxBM
      D₃ := hTripleMiddle
      hPairFirst := hAuxBN
      hPairSecond := hAuxEC
      hCastEstimate := hTripleLast
      hEpsilonSumBound := hFourThird
      hDeltaSumBound2 := hSixThird
      hUAddLogLeUS := hUSLower
      hThirdSumBound := hAuxEF
      hLeftFactorLe := hFiveLast
      hCardFactorLe := hMainV
      hSupportFinite := hFourLast
      hCoeffLe4 := hMainU
      hFinalAux2 := hFiveFourth
      hFinalFirst := hSixFifth
      hFinalSecond := hSixLast
      hFinalThird := hAuxEG
      hFinalFourth := hAuxEH
      hSqrtFactorLe := hSixFourth }

end ZetaTheory.DefectVanishesOn.BlockApproximation
