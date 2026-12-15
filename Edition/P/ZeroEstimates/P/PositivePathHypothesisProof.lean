/- Reading edition
Proves that a mean of nonnegative reals is at most the root mean square, bounds the
proportion of bad configurations, and combines these to establish the positive path
hypothesis with exponent 300.
-/

module
public import P.ZeroEstimates.P.PositivePathHypothesisStatement
public import P.ZeroEstimates.I.IntegerNodeFiberInterpolationAtZero
public import P.ZeroEstimates.S.ShortPrimeIntervalErrorEstimates
public import P.ZeroEstimates.P.PrimeWeightingProductScaleTransfer
public import P.ZeroEstimates.S.SampledFiberDigitSumDistance
public import P.ZeroEstimates.T.ThreeDigitSchemeStabilizerSetup
import P.Auxiliary.F.FiniteBoxSumsAndGramPairings

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.WeightParameters ZeroEstimates.Truncation3

theorem mean_le_sqrt_mean_sq2 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]


open Classical in
theorem card_bad_configurations_le (w : Setup2) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {S t e : ℝ} {k Y N' n i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {firstCoord secondCoord : SampleDomain → ZMod ((P : ℕ) ^ n)} {G : Subgroup RenamingGroup} [Fintype G] {ε₁ δ' δ η ζ : ℝ}
    (F : ChebyshevPositionData (w.sys P h7) n firstCoord secondCoord t ((k : ℝ) * t) e S k i₀ om (sourceDigitIndices Y N') G Y N'
      (LocalEstimates10.threeBranchMatrices Y S) ε₁ δ' δ S η (δ ^ 2 / 4) ζ)
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (hScaleLeY : LocalEstimates10.threeBranchMatrices Y S ≤ Y) (hk : k ≤ LocalEstimates10.threeBranchMatrices Y S) (ht : 0 < t)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1) [NeZero (LocalEstimates10.threeBranchMatrices Y S)]
    (hCompatible6 : Y ≤ (P : ℕ)) (hPLeYAddH : (P : ℕ) ≤ Y + LocalEstimates10.threeBranchMatrices Y S) (hFourHAddKLeP : 4 * LocalEstimates10.threeBranchMatrices Y S + k ≤ (P : ℕ))
    (hSqrtErrorLe : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / LocalEstimates10.threeBranchMatrices Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (hScaledPairErrorLe : (k : ℝ) * (k + 1) / LocalEstimates10.threeBranchMatrices Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin (LocalEstimates10.threeBranchMatrices Y S)) × G =>
        ¬ (branchMatrixData (G := G) w.A Y N' (LocalEstimates10.threeBranchMatrices Y S) t (1 / 2 + e.toNNReal) hY hN hScaleLeY hk ht hθ hθ₁ x).Good P).card
        : ℝ) / Fintype.card (Fin k → (Bool × Fin (LocalEstimates10.threeBranchMatrices Y S)) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × Fin (LocalEstimates10.threeBranchMatrices Y S)) × G,
        if (branchMatrixData (G := G) w.A Y N' (LocalEstimates10.threeBranchMatrices Y S) t (1 / 2 + e.toNNReal) hY hN hScaleLeY hk ht hθ hθ₁ x).Good P
        then dist ((branchMatrixData (G := G) w.A Y N' (LocalEstimates10.threeBranchMatrices Y S) t (1 / 2 + e.toNNReal) hY hN hScaleLeY hk ht hθ hθ₁
            x).branchAverage P (w.A.res P) (w.coneSum2 P n ![om, om] ![firstCoord, secondCoord]))
          (w.coneSum2 P n ![upperThreshold2 (signedRampDifference t ((k : ℝ) * t)) e om, lowerThreshold2 e om] ![firstCoord, secondCoord]) else 0) /
      Fintype.card (Fin k → (Bool × Fin (LocalEstimates10.threeBranchMatrices Y S)) × G) ≤ S⁻¹ ^ 8 := by
  set H' := LocalEstimates10.threeBranchMatrices Y S with hHPos3
  set D := branchMatrixData (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN hScaleLeY hk ht hθ hθ₁ with hD
  set goodTuple : (Fin k → (Bool × Fin H') × G) → Prop := fun x => IsInjectiveInSet (orbitPoint5 (P : ℕ) Y H' G) (excludedProjectivePoints (P : ℕ) H' k) x
    with hGEq3
  have hGrowthOfGoodTuple : ∀ x, goodTuple x → (D x).Good P := fun x hx =>
    (good_prime_iff_corrected_injective w.A hY hN hScaleLeY hk ht hθ hθ₁ hCompatible6 hPLeYAddH hFourHAddKLeP x).2 (by rw [ensure_injective_eq_self hk hx]; exact hx)
  have hEvaluationBound := bad_tuple_fraction_le (G := G) hScaleLeY hk hCompatible6 hPLeYAddH hFourHAddKLeP
  have hTupleCardPos : (0 : ℝ) < Fintype.card (Fin k → (Bool × Fin H') × G) := by
    have : Nonempty (Fin k → (Bool × Fin H') × G) := ⟨defaultBranchSample hk⟩
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have hKRatioNonneg : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have hKRatioLeHalfInvSEight : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right hKRatioNonneg hS2
      _ ≤ S⁻¹ ^ 8 / 2 := hScaledPairErrorLe
  have hInvSEightNonneg : 0 ≤ S⁻¹ ^ 8 := by positivity
  have hBadTupleCardBound : ((Finset.univ.filter fun x => ¬ (D x).Good P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ goodTuple x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (hGrowthOfGoodTuple x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (D x).Good P).card : ℝ) / Fintype.card (Fin k → (Bool × Fin H') × G)
        ≤ (Finset.univ.filter fun x => ¬ goodTuple x).card / Fintype.card (Fin k → (Bool × Fin H') × G) :=
          div_le_div_of_nonneg_right hBadTupleCardBound hTupleCardPos.le
      _ ≤ (k : ℝ) * (k + 1) / H' := hEvaluationBound
      _ ≤ S⁻¹ ^ 8 := by linarith
  · have hPairEvaluationEq : w.coneSum2 P n ![upperThreshold2 (signedRampDifference t ((k : ℝ) * t)) e om, lowerThreshold2 e om] ![firstCoord, secondCoord] =
        (w.core P).shiftIncrement (layeredDigitSum (w.sys P h7) n (boundedXProfile t ((k : ℝ) * t) e om) firstCoord ⊞₂
          layeredDigitSum (w.sys P h7) n (sideLengthProfile e om) secondCoord) := by
      simp only [Setup2.coneSum2, cone_sum_fin_two, Setup2.cone2, dif_pos h7, Core.pushforward_add, boundedXProfile, sideLengthProfile,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    set pointSum := layeredDigitSum (w.sys P h7) n (boundedXProfile t ((k : ℝ) * t) e om) firstCoord ⊞₂ layeredDigitSum (w.sys P h7) n (sideLengthProfile e om) secondCoord
      with hRewrite10
    set d : (Fin k → (Bool × Fin H') × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (sampledProjectiveLimit (P : ℕ) (orbitPoint5 (P : ℕ) Y H' G)
          (orbitFieldElement (w.sys P h7) n om firstCoord secondCoord t e Y N' H' (sourceDigitIndices Y N') G) y).eval2
            ((0 : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) pointSum with hd
    have hStepDistLe : ∀ x, (D x).Good P → dist ((D x).branchAverage P (w.A.res P) (w.coneSum2 P n ![om, om] ![firstCoord, secondCoord]))
        (w.coneSum2 P n ![upperThreshold2 (signedRampDifference t ((k : ℝ) * t)) e om, lowerThreshold2 e om] ![firstCoord, secondCoord]) = d (ensureInjectiveSample Y H' hk x) := by
      intro x hx
      rw [prime_power_lift_estimate w h7 ![firstCoord, secondCoord] hY hN hScaleLeY hk ht hθ hθ₁ x hx, hPairEvaluationEq, (w.core P).isometry_pushforward.dist_eq]
      rfl
    have hDLeTwentySSq : ∀ y, d y ≤ 20 * S ^ 2 := fun y => fiber_dist_le_uniform F y
    have hDNonneg : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have hTwentySSqNonneg : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have hConditionalDistBound : ∀ x, (if (D x).Good P then dist ((D x).branchAverage P (w.A.res P) (w.coneSum2 P n ![om, om] ![firstCoord, secondCoord]))
        (w.coneSum2 P n ![upperThreshold2 (signedRampDifference t ((k : ℝ) * t)) e om, lowerThreshold2 e om] ![firstCoord, secondCoord]) else 0) ≤
        (if goodTuple x then d x else 0) + (if goodTuple x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (D x).Good P <;> by_cases hx : goodTuple x
      · rw [if_pos hg, if_pos hx, if_pos hx, hStepDistLe x hg, ensure_injective_eq_self hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, hStepDistLe x hg, zero_add]; exact hDLeTwentySSq _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact hDNonneg x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact hTwentySSqNonneg
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × Fin H') × G))) => hConditionalDistBound x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × Fin H') × G, if goodTuple x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ goodTuple x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have hExpectationBound := expected_fiber_dist_sq_le F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at hExpectationBound
    have hj := mean_le_sqrt_mean_sq2 (fun x => if goodTuple x then d x else 0)
      (fun x => by by_cases hx : goodTuple x <;> simp only [hx, if_true, if_false] <;> [exact hDNonneg x; exact le_rfl])
    have hsq : ∀ x, (if goodTuple x then d x else 0) ^ 2 = if goodTuple x then d x ^ 2 else 0 := fun x => by
      by_cases hx : goodTuple x <;> simp [hx]
    simp only [hsq] at hj
    have hA : (∑ x, if goodTuple x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) ≤ S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans hSqrtErrorLe)
      simpa only [one_div] using hExpectationBound
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ goodTuple x).card : ℝ) /
        Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ goodTuple x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left hEvaluationBound hTwentySSqNonneg
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := hScaledPairErrorLe
    calc _ ≤ ((∑ x, if goodTuple x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ goodTuple x).card) /
          Fintype.card (Fin k → (Bool × Fin H') × G) := div_le_div_of_nonneg_right hsum hTupleCardPos.le
      _ = (∑ x, if goodTuple x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ goodTuple x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring


theorem positivePathHypothesis_holds : positivePathHypothesis := by
  refine ⟨300, ?_⟩
  intro w ω S G hR t k Y B i₀ n N' _ ht hk hY hB2 hIndexCondition hBS hn hq hlq
  have hS : (100 : ℝ) ≤ S := hR.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.weightSum3
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have hLogYNPrimeLeHalfS : Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have hPrimeInterval : ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) := fun P hP => by
    have h1 := hB2 P hP
    rwa [← inv_pow] at h1
  have num := fun P (hP : P ∈ ω.S) =>
    LocalEstimates10.short_interval_parameter_bounds hS ht hk hY (hPrimeInterval P hP).1 (hPrimeInterval P hP).2 hq' hLogYNPrimeLeHalfS
  obtain ⟨⟨hnS, -, hNumericCondition, hKCube, -, -, hLogLt⟩, ⟨hOneLeH, -, hScaleLeY, -, -, -⟩, ⟨hYAux, hN2, hKAux, hExpansion⟩, -, -, -⟩ := num P₀ hP₀
  have hζ1 : (S ^ 300)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  refine ⟨?_, uniformBoxBound_product_scale hYAux hN2 hS1 hExpansion hB2 hζ1 hq⟩
  intro om hom hle hStepDistLe _
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast hIndexCondition
  have he0 : 0 < e := by positivity
  have hELeQuarter : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hyps : ProfileHypotheses t ((k : ℝ) * t) e S k i₀ n om :=
    { t_pos := by linarith
      k_pos := by omega
      logBalancedWordCount_eq_sum := rfl
      tPowInvPos := he0
      power_bound := hELeQuarter
      hNBound5 := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      toBoundedStep := hom
      omega_le := hle
      hOmegaStep := hStepDistLe }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (hPrimeInterval P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hex : ∀ P (hP : P ∈ ω.S), ∃ firstCoord secondCoord : SampleDomain → ZMod ((P : ℕ) ^ n),
      Bounds5 (LocalEstimates10.totalLocalDefect P n N') ![firstCoord, secondCoord] (integerDigitPair Y N') ∧
      ∀ᶠ I in Filter.atTop, ∀ [Fintype (Lift.finiteStabilizer (restrictTo (sourceDigitIndices Y N')) I)],
        Nonempty (ChebyshevPositionData (w.sys P (h7 P hP)) n firstCoord secondCoord t ((k : ℝ) * t) e S k i₀ om (sourceDigitIndices Y N')
          (Lift.finiteStabilizer (restrictTo (sourceDigitIndices Y N')) I) Y N' (LocalEstimates10.threeBranchMatrices Y S) (LocalEstimates10.inverseSumScale S k) (1 / k)
          (S⁻¹ ^ 30) S (LocalEstimates10.globalDefectError S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) := by
    intro P hP
    obtain ⟨⟨hInitialCondition2, hnp, hNumericCondition2, hKCube2, hKBound, hYProp, hLogLePow⟩, ⟨hOneLeH2, hHPrimeLeP, hPrimeCondition, hPLeYAddH, hFourHAddKLeP, hPrimeAux⟩, ⟨hNSpec3, hNLower, -, -⟩,
      ⟨hPPowLeNPrime, hQ, -, hτ, -, -, hErrorLeOne7⟩, ⟨hErrorTermNonneg3, hDerivedEstimate, hδ1, hZetaBound5⟩, -⟩ := num P hP
    exact digit_lift_profile_estimate (w.sys P (h7 P hP)) w.uniform_zilber_pink_of_reduction hyps hNSpec3 hNLower hYProp hQ hPPowLeNPrime hS1 hInitialCondition2 hnp hLogLePow hNumericCondition2
      (by omega) hPrimeCondition hPrimeAux hZetaBound5 (by positivity) hFourHAddKLeP hKCube2 hKBound hτ hErrorLeOne7 hErrorTermNonneg3 hDerivedEstimate hδ1 (by positivity)
  choose firstCoord secondCoord hE hI using hex
  have hEventuallyForAllPrimes : ∀ᶠ I in Filter.atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.finiteStabilizer (restrictTo (sourceDigitIndices Y N')) I)],
        Nonempty (ChebyshevPositionData (w.sys P (h7 P hP)) n (firstCoord P hP) (secondCoord P hP) t ((k : ℝ) * t) e S k i₀ om
          (sourceDigitIndices Y N') (Lift.finiteStabilizer (restrictTo (sourceDigitIndices Y N')) I) Y N' (LocalEstimates10.threeBranchMatrices Y S) (LocalEstimates10.inverseSumScale S k)
          (1 / k) (S⁻¹ ^ 30) S (LocalEstimates10.globalDefectError S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) :=
    (Filter.eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ => hx
  obtain ⟨I, hI2⟩ := hEventuallyForAllPrimes.exists
  haveI : Finite (Lift.finiteStabilizer (restrictTo (sourceDigitIndices Y N')) I) := Lift.finite_finiteStabilizer _ _
  letI : Fintype (Lift.finiteStabilizer (restrictTo (sourceDigitIndices Y N')) I) := Fintype.ofFinite _
  haveI : NeZero (LocalEstimates10.threeBranchMatrices Y S) := ⟨by omega⟩
  have hTPos : 0 < t := by linarith
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  refine ⟨Fin k → (Bool × Fin (LocalEstimates10.threeBranchMatrices Y S)) × Lift.finiteStabilizer (restrictTo (sourceDigitIndices Y N')) I, inferInstance,
    ⟨defaultBranchSample hKAux⟩, branchMatrixData w.A Y N' (LocalEstimates10.threeBranchMatrices Y S) t (1 / 2 + e.toNNReal) hYAux hN2 hScaleLeY hKAux hTPos hθ hθ₁, ?_⟩
  intro P hP
  obtain ⟨F⟩ := hI2 P hP hP
  obtain ⟨⟨-, -, -, -, -, hCompatible6, -⟩, ⟨-, -, -, hPLeYAddH, hFourHAddKLeP, -⟩, -, ⟨-, -, -, -, hPrimeParameterBound, -, -⟩, -, ⟨hSqrtErrorLe, hScaledPairErrorLe⟩⟩ := num P hP
  have hStepDistLe := card_bad_configurations_le w (h7 P hP) F hYAux hN2 hScaleLeY hKAux hTPos hθ hθ₁ hCompatible6 hPLeYAddH hFourHAddKLeP hSqrtErrorLe hScaledPairErrorLe hS1
  refine ⟨hStepDistLe.1, ![firstCoord P hP, secondCoord P hP], ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans hPrimeParameterBound⟩, hStepDistLe.2⟩

end ZeroEstimates
