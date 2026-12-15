/- Reading edition
Proves that reciprocal logarithms tend to zero from above, deduces positive logarithmic
density for split primes of a number field, and extracts dyadic intervals with linear
prime-logarithm sum lower bounds.
-/

module

public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.ZeroEstimates.S.SplitPrimeReciprocalWindow
public import P.ZeroEstimates.D.DyadicReciprocalAndLogSumBounds

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology NumberField


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

theorem tendsto_div_log_atTop_nhdsGT_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => b / Real.log x) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [div_eq_mul_inv] using (Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul b
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos hb (Real.log_pos hx)

theorem isLogDenseModuli_splitPrimes : isLogDenseModuli (splitPrimes L) := by
  classical
  intro A hA
  obtain ⟨K, hK⟩ := split_prime_dirichlet_log_bound L
  obtain ⟨C, hC, hCEstimate⟩ := prime_sum_eventually_le_const_div
  set n : ℝ := (Module.finrank ℚ L : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Module.finrank_pos
  set K₀ := max K 0 with hK₀
  set M := rexp (3 * n + 2 * K₀) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hMPos : 0 < M := by positivity
  set a := 1 / (M * rexp 1 * C * A) with ha
  have ha0 : 0 < a := by positivity
  set B := C / a + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B, 1, one_pos, ?_⟩
  have t1 := tendsto_div_log_atTop_nhdsGT_zero ha0
  have t2 := tendsto_div_log_atTop_nhdsGT_zero (mul_pos hMPos ha0)
  have hInvALimit := tendsto_div_log_atTop_nhdsGT_zero (by positivity : (0 : ℝ) < 1 / A)
  filter_upwards [t1.eventually hK, t2.eventually hK, t1.eventually hCEstimate, hInvALimit.eventually hCEstimate,
    eventually_gt_atTop 1] with x h1 h2 h3 h4 hx
  have hLogXLower2 : 0 < Real.log x := Real.log_pos hx
  set ε := a / Real.log x with hε
  have hε0 : 0 < ε := div_pos ha0 hLogXLower2
  have hMaDivLogEq : M * a / Real.log x = M * ε := by rw [hε, mul_div_assoc]
  have hη : 1 / A / Real.log x = 1 / (A * Real.log x) := by rw [div_div]
  rw [hMaDivLogEq] at h2
  rw [hη] at h4
  set φ₁ := ∑' m, splitPrimeTerm L ε m
  set φ₂ := ∑' m, splitPrimeTerm L (M * ε) m
  have hLogInvMEpsEq : Real.log (1 / (M * ε)) = Real.log (1 / ε) - Real.log M := by
    rw [show 1 / (M * ε) = (1 / ε) / M by field_simp, Real.log_div (by positivity) hMPos.ne']
  have hdiff : 3 ≤ φ₁ - φ₂ := by
    have hLogMEq : Real.log M = 3 * n + 2 * K₀ := Real.log_exp _
    have a1 := (abs_le.mp h1).1
    have a2 := (abs_le.mp h2).2
    rw [hLogInvMEpsEq, hLogMEq] at a2
    have hKLeKZero : K ≤ K₀ := le_max_left _ _
    have : 3 * n ≤ n * (φ₁ - φ₂) := by nlinarith
    nlinarith
  have hs1 := summable_splitPrimeTerm L hε0
  have hMEpsEstimate := summable_splitPrimeTerm L (mul_pos hMPos hε0)
  have hZeroOffInterval : ∀ m ∉ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊, splitPrimeWindowWeight L x A B m = 0 := fun m hm => by
    simp [splitPrimeWindowWeight, hm]
  have hIntervalSummable : Summable (splitPrimeWindowWeight L x A B) := summable_of_ne_finset_zero hZeroOffInterval
  have hsa := (summable_log_weighted_prime_term (by positivity : (0 : ℝ) < 1 / (A * Real.log x))).mul_left
    (M * ε * rexp 1)
  have hScaledSummable := (summable_log_weighted_prime_term hε0).mul_left (1 / (B * Real.log x))
  have hsum : φ₁ - φ₂ ≤ M * ε * rexp 1 * ∑' m, logWeightedPrimeTerm (1 / (A * Real.log x)) m +
      ∑' m, splitPrimeWindowWeight L x A B m + 1 / (B * Real.log x) * ∑' m, logWeightedPrimeTerm ε m := by
    rw [← Summable.tsum_sub hs1 hMEpsEstimate, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add hsa hIntervalSummable, ← Summable.tsum_add (hsa.add hIntervalSummable) hScaledSummable]
    exact Summable.tsum_le_tsum (fun m => split_prime_diff_le_window_and_tails L hx hA hB0 hε0 hM1 m)
      (hs1.sub hMEpsEstimate) ((hsa.add hIntervalSummable).add hScaledSummable)
  have hMEpsScaledSumLeOne : M * ε * rexp 1 * ∑' m, logWeightedPrimeTerm (1 / (A * Real.log x)) m ≤ 1 := by
    calc M * ε * rexp 1 * ∑' m, logWeightedPrimeTerm (1 / (A * Real.log x)) m
        ≤ M * ε * rexp 1 * (C / (1 / (A * Real.log x))) := by gcongr
      _ = 1 := by
        rw [hε, ha]
        field_simp
  have hInvBLogScaledSumLeOne : 1 / (B * Real.log x) * ∑' m, logWeightedPrimeTerm ε m ≤ 1 := by
    calc 1 / (B * Real.log x) * ∑' m, logWeightedPrimeTerm ε m ≤ 1 / (B * Real.log x) * (C / ε) := by
          gcongr
      _ = C / (a * B) := by
          rw [hε]
          field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity), hB, mul_add, mul_div_cancel₀ _ ha0.ne']
          linarith
  have hmid : ∑' m, splitPrimeWindowWeight L x A B m =
      ∑ q ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ with q ∈ splitPrimes L, (1 : ℝ) / q := by
    rw [tsum_eq_sum hZeroOffInterval, Finset.sum_filter]
    exact Finset.sum_congr rfl fun m hm => by simp [splitPrimeWindowWeight, hm]
  rw [← hmid]
  linarith

open scoped Classical in
theorem exists_dyadic_splitPrimes_log_sum {A : ℝ} (hA : 0 < A) :
    ∃ B c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∃ Y : ℝ, x ^ A ≤ Y ∧ Y ≤ x ^ B ∧
      c * Y ≤ ∑ p ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with p ∈ splitPrimes L, Real.log p := by
  obtain ⟨B', c', hc', hPrimeSumEstimate⟩ := isLogDenseModuli_splitPrimes L A hA
  set D := max (B' - A) 0 / Real.log 2 with hD
  have hD0 : 0 ≤ D := div_nonneg (le_max_right _ _) (Real.log_nonneg one_le_two)
  refine ⟨B', A * c' / (D + 1), by positivity, ?_⟩
  filter_upwards [hPrimeSumEstimate, eventually_ge_atTop (rexp 1)] with x hx hxe
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hxe
  have hLogXLower2 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hx0 : 1 ≤ x ^ A := Real.one_le_rpow hx1.le hA.le
  have hXPowALeXPowBPrime : x ^ A ≤ x ^ B' := by
    obtain ⟨q, hq⟩ := Finset.nonempty_of_sum_ne_zero (by linarith : (∑ q ∈ Finset.Icc ⌈x ^ A⌉₊
      ⌊x ^ B'⌋₊ with q ∈ splitPrimes L, (1 : ℝ) / q) ≠ 0)
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    calc x ^ A ≤ q := Nat.ceil_le.mp hq.1.1
      _ ≤ x ^ B' := (Nat.le_floor_iff (by positivity)).mp hq.1.2
  obtain ⟨j, hjRange, hYUpper, hjEstimate⟩ := exists_dyadic_reciprocal_sum_ge (splitPrimes L) hx0 hXPowALeXPowBPrime hx
  set J := ⌊Real.logb 2 (x ^ B' / x ^ A)⌋₊ with hIndexJ
  set Y := (2 : ℝ) ^ j * x ^ A with hY
  have hXPowALeY : x ^ A ≤ Y := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have hOneLeY : 1 ≤ Y := hx0.trans hXPowALeY
  refine ⟨Y, hXPowALeY, hYUpper, ?_⟩
  have hALogXLeLogY : A * Real.log x ≤ Real.log Y := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by positivity) hXPowALeY
  have hJSuccLeLogBound : (J : ℝ) + 1 ≤ (D + 1) * Real.log x := by
    have hLogBaseTwoRatioEq : Real.logb 2 (x ^ B' / x ^ A) = (B' - A) * Real.log x / Real.log 2 := by
      rw [Real.logb, Real.log_div (by positivity) (by positivity),
        Real.log_rpow (by linarith), Real.log_rpow (by linarith)]
      ring
    have h1 : (J : ℝ) ≤ D * Real.log x := by
      calc (J : ℝ) ≤ Real.logb 2 (x ^ B' / x ^ A) :=
            Nat.floor_le (Real.logb_nonneg one_lt_two ((one_le_div (by positivity)).mpr hXPowALeXPowBPrime))
        _ = (B' - A) * Real.log x / Real.log 2 := hLogBaseTwoRatioEq
        _ ≤ max (B' - A) 0 * Real.log x / Real.log 2 := by
            gcongr
            exact le_max_left _ _
        _ = D * Real.log x := by
            rw [hD]
            ring
    nlinarith
  have hJSuccPos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  calc A * c' / (D + 1) * Y = Y * (A * Real.log x) * (c' / ((D + 1) * Real.log x)) := by
        field_simp
    _ ≤ Y * Real.log Y * (c' / ((J : ℝ) + 1)) := by
        gcongr
        exact mul_nonneg (by positivity) (Real.log_nonneg hOneLeY)
    _ ≤ Y * Real.log Y * ∑ q ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with q ∈ splitPrimes L, (1 : ℝ) / q := by
        gcongr
        exact mul_nonneg (by positivity) (Real.log_nonneg hOneLeY)
    _ ≤ _ := mul_log_reciprocal_sum_le_log_sum (splitPrimes L) hOneLeY

end ZeroEstimates
