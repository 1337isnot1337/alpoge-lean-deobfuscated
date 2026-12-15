/- Reading edition
Transfers a distance bound for reduced sums sharing a centered summand at most good primes
to the original sums with additive error 20e.
-/

module
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
public import P.ZeroEstimates.R.RationalApproximationOfFiniteBoxSums

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem ratio_le_one_tenth_of_power_bounds {t c H K Λ : ℝ} (ht : 10 ^ 4 ≤ t) (hc : c ≤ 10 ^ 16) (hH : H ≤ c * t ^ 3)
    (hK : 1 ≤ K * t ^ 4) (hΛ : t ^ 20 ≤ Λ) : H / (K * Λ) ≤ 1 / 10 := by
  have hScalarCondition : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hK0 : 0 < K := by
    by_contra hk
    push_neg at hk
    have : K * t ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (pow_nonneg hScalarCondition.le 4)
    linarith
  have hTSixteenLeKLambda : t ^ 16 ≤ K * Λ := by
    calc t ^ 16 = 1 * t ^ 16 := by ring
      _ ≤ (K * t ^ 4) * t ^ 16 := mul_le_mul_of_nonneg_right hK (pow_nonneg hScalarCondition.le 16)
      _ = K * t ^ 20 := by ring
      _ ≤ K * Λ := mul_le_mul_of_nonneg_left hΛ hK0.le
  have h13 : (10 : ℝ) ^ 17 ≤ t ^ 13 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 13)
  have hc3 : c * t ^ 3 ≤ 10 ^ 16 * t ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hScalarCondition.le 3)
  have hKLambdaPos : 0 < K * Λ := lt_of_lt_of_le (pow_pos hScalarCondition 16) hTSixteenLeKLambda
  rw [div_le_iff₀ hKLambdaPos]
  have : 10 ^ 16 * t ^ 3 * 10 ≤ t ^ 16 := by
    calc 10 ^ 16 * t ^ 3 * 10 = 10 ^ 17 * t ^ 3 := by ring
      _ ≤ t ^ 13 * t ^ 3 := mul_le_mul_of_nonneg_right h13 (pow_nonneg hScalarCondition.le 3)
      _ = t ^ 16 := by ring
  nlinarith

variable (w : Setup2)

theorem Setup2.reduce_boxAdd_error_of_dist_le (P : Nat.Primes) {x f y z : w.A.M.F} {a b c : ℝ} (hy : dist y x ≤ a)
    (hz : dist z f ≤ b) (hd : dist (w.A.restrictValue P (y ⊞₂ z)) (w.A.restrictValue P y ⊞₂ w.A.restrictValue P z) ≤ c) :
    dist (w.A.restrictValue P (x ⊞₂ f)) (w.A.restrictValue P x ⊞₂ w.A.restrictValue P f) ≤ 2 * (a + b) + c := by
  have h1 : dist (w.A.restrictValue P (x ⊞₂ f)) (w.A.restrictValue P (y ⊞₂ z)) ≤ a + b := by
    refine le_trans (w.reduceFiltration_dist_le P _ _) (le_trans (dist_box_eq_of_compatible _ _ _ _) ?_)
    rw [dist_comm x, dist_comm f]
    exact add_le_add hy hz
  have h3 : dist (w.A.restrictValue P y ⊞₂ w.A.restrictValue P z) (w.A.restrictValue P x ⊞₂ w.A.restrictValue P f) ≤ a + b :=
    le_trans (dist_box_eq_of_compatible _ _ _ _)
      (add_le_add (le_trans (w.reduceFiltration_dist_le P _ _) hy) (le_trans (w.reduceFiltration_dist_le P _ _) hz))
  calc dist (w.A.restrictValue P (x ⊞₂ f)) (w.A.restrictValue P x ⊞₂ w.A.restrictValue P f)
      ≤ dist (w.A.restrictValue P (x ⊞₂ f)) (w.A.restrictValue P (y ⊞₂ z)) +
          dist (w.A.restrictValue P (y ⊞₂ z)) (w.A.restrictValue P y ⊞₂ w.A.restrictValue P z) +
          dist (w.A.restrictValue P y ⊞₂ w.A.restrictValue P z) (w.A.restrictValue P x ⊞₂ w.A.restrictValue P f) := dist_triangle4 _ _ _ _
    _ ≤ (a + b) + c + (a + b) := by gcongr
    _ = 2 * (a + b) + c := by ring

theorem Setup2.dist_boxAdd_le_of_most_reductions (sc : InfiniteDepthScaling) {x x' f : w.A.M.F} {pathRadius pathBound errorTerm9 : ℝ}
    (hx : w.PathApproximation x sc.G sc.G sc.e) (hx' : w.PathApproximation x' sc.G sc.G sc.e) (hErrorNonneg19 : f.mean2 = 0)
    (hf : w.PathApproximation f pathRadius pathBound sc.e) (hOneLeRadius3 : 1 ≤ pathRadius) (hPathLengthLe : pathRadius ≤ 10 * (sc.G / sc.e)) (hPathBoundNonneg : 0 ≤ pathBound)
    (hBf : pathBound ≤ 3000 * sc.G)
    (h : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.A.restrictValue P x ⊞₂ w.A.restrictValue P f) (w.A.restrictValue P x' ⊞₂ w.A.restrictValue P f) ≤ errorTerm9) :
    dist (x ⊞₂ f) (x' ⊞₂ f) ≤ errorTerm9 + 20 * sc.e := by
  have he : 0 < sc.e := sc.tPowInvPos
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hELeInvT : sc.e ≤ 1 / sc.T := sc.power_bound
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans hELeInvT (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT hTLeG
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.lambdaLe
  obtain ⟨t, htDef⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← htDef] at hΛ
  have hTermLeTenT : pathRadius ≤ 10 * t := by rw [htDef]; exact hPathLengthLe
  have hTMulE : t * sc.e = sc.G := by rw [htDef, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [htDef, le_div_iff₀ he]; nlinarith
  have hGLeT : sc.G ≤ t := by rw [htDef, le_div_iff₀ he]; nlinarith
  have hOneLeTMulE : 1 ≤ t * sc.e := by rw [hTMulE]; linarith
  have hScalarCondition : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hTNeZero : t ≠ 0 := hScalarCondition.ne'
  have htLeCube : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg hScalarCondition.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  obtain ⟨δ, hDeltaDef⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hDeltaDef]; positivity
  have hDeltaNeZero : δ ≠ 0 := hδ.ne'
  have hδ1 : δ ≤ 1 := by rw [hDeltaDef]; linarith
  have hS1 : sc.G + 2 * δ ≤ 11 * t := by rw [hDeltaDef]; linarith
  have hTermAddDeltaLeElevenT : pathRadius + 2 * δ ≤ 11 * t := by rw [hDeltaDef]; linarith [hTermLeTenT]
  obtain ⟨y₁, z₁, hy₁, hz₁, -, -, -, hm₁⟩ := w.exists_box_sum_approx hx hf hδ hS1 hTermAddDeltaLeElevenT
  obtain ⟨y₂, z₂, hy₂, hz₂, -, -, -, hm₂⟩ := w.exists_box_sum_approx hx' hf hδ hS1 hTermAddDeltaLeElevenT
  obtain ⟨K₁, hKOneDef⟩ : ∃ K, K = δ ^ 2 / (8 * (11 * t)) := ⟨_, rfl⟩
  have hK₁ : 0 < K₁ := by rw [hKOneDef]; exact div_pos (pow_pos hδ 2) (by linarith)
  have hScaledKOneEqDeltaSq : 8 * (11 * t) * K₁ = δ ^ 2 := by rw [hKOneDef]; field_simp
  have hq : 2 * (11 * t) / δ ≤ 2200 * t ^ 2 := by
    rw [div_le_iff₀ hδ, hDeltaDef]; nlinarith
  have hH₁ : sc.G + pathBound + 2000 * (11 * t) * (2 * (11 * t) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have : 2000 * (11 * t) * (2 * (11 * t) / δ) ≤ 2000 * (11 * t) * (2200 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    linarith only [this, hGLeT, htLeCube, hBf, hScalarCondition]
  have hOneLeKOneTFour : 1 ≤ K₁ * t ^ 4 := by
    have : K₁ * t ^ 4 = sc.G ^ 2 * t / 880000 := by
      rw [hKOneDef, hDeltaDef, ← hTMulE]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    have hTenPowLeGSq : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
      norm_num at this ⊢; linarith
    linarith only [mul_le_mul hTenPowLeGSq ht (by norm_num) (by positivity)]
  have hs₁ := ratio_le_one_tenth_of_power_bounds ht (by norm_num) hH₁ hOneLeKOneTFour hΛ
  have hMostGoodPrimes : sc.ω.ForMostGoodPrimes (1 / 2 + (sc.G + pathBound + 2000 * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ) +
      (sc.G + pathBound + 2000 * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ)) fun P =>
        dist (w.A.restrictValue P (x ⊞₂ f)) (w.A.restrictValue P (x' ⊞₂ f)) ≤ errorTerm9 + 8 * sc.e + 18 * δ := by
    have m₁ := hm₁ sc.ω K₁ hK₁
    have m₂ := hm₂ sc.ω K₁ hK₁
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω h m₁) m₂)
      (le_of_eq (by ring)) ?_
    rintro P - ⟨⟨hP, hP₁, -⟩, hP₂, -⟩
    rw [hScaledKOneEqDeltaSq] at hP₁ hP₂
    have d₁ := w.reduce_boxAdd_error_of_dist_le P hy₁ hz₁ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₁; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    have d₂ := w.reduce_boxAdd_error_of_dist_le P hy₂ hz₂ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₂; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    calc dist (w.A.restrictValue P (x ⊞₂ f)) (w.A.restrictValue P (x' ⊞₂ f))
        ≤ dist (w.A.restrictValue P (x ⊞₂ f)) (w.A.restrictValue P x ⊞₂ w.A.restrictValue P f) +
            dist (w.A.restrictValue P x ⊞₂ w.A.restrictValue P f) (w.A.restrictValue P x' ⊞₂ w.A.restrictValue P f) +
            dist (w.A.restrictValue P x' ⊞₂ w.A.restrictValue P f) (w.A.restrictValue P (x' ⊞₂ f)) := dist_triangle4 _ _ _ _
      _ ≤ (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) + errorTerm9 +
            (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) := by
          rw [dist_comm (w.A.restrictValue P x' ⊞₂ w.A.restrictValue P f)]
          exact add_le_add (add_le_add d₁ hP) d₂
      _ = errorTerm9 + 8 * sc.e + 18 * δ := by ring
  obtain ⟨yx, hYxMem, hyx⟩ := id hx
  obtain ⟨yx', hYxPrimeMem, hyx'⟩ := id hx'
  have hOneLeG : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨u, hu, hud, -⟩ := exists_rat_approx_box_add w hYxMem hErrorNonneg19 hf hδ hδ1 hOneLeG hOneLeRadius3 rfl rfl
  obtain ⟨u', hu', hUPrimeD, -⟩ := exists_rat_approx_box_add w hYxPrimeMem hErrorNonneg19 hf hδ hδ1 hOneLeG hOneLeRadius3 rfl rfl
  have hA : w.PathApproximation (x ⊞₂ f) (2 * (sc.G + pathRadius + 4))
      (sc.G + pathBound + 2000 * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u, hu, ?_⟩
    calc dist u (x ⊞₂ f) ≤ dist u (yx ⊞₂ f) + dist (yx ⊞₂ f) (x ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx x + dist f f) := add_le_add hud (dist_box_eq_of_compatible _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hA' : w.PathApproximation (x' ⊞₂ f) (2 * (sc.G + pathRadius + 4))
      (sc.G + pathBound + 2000 * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u', hu', ?_⟩
    calc dist u' (x' ⊞₂ f) ≤ dist u' (yx' ⊞₂ f) + dist (yx' ⊞₂ f) (x' ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx' x' + dist f f) := add_le_add hUPrimeD (dist_box_eq_of_compatible _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hS₂ : sc.G + pathRadius + 4 ≤ 12 * t := by linarith [hTermLeTenT]
  have hOneLeGAddTerm : 1 ≤ sc.G + pathRadius + 4 := by linarith
  have hTMulOneLeTMulTE : t * 1 ≤ t * (t * sc.e) := mul_le_mul_of_nonneg_left hOneLeTMulE hScalarCondition.le
  have hq₂ : 2 * (sc.G + pathRadius + 4) / δ ≤ 2400 * t ^ 2 := by
    rw [div_le_iff₀ hδ, hDeltaDef]; linarith only [hTMulOneLeTMulTE, hS₂]
  have hLogRatioNonneg : 0 ≤ Real.log (2 * (sc.G + pathRadius + 4) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ, hDeltaDef]; linarith)
  have hLogRatioLeScaledTSq : Real.log (2 * (sc.G + pathRadius + 4) / δ) ≤ 2400 * t ^ 2 :=
    le_trans (Real.log_le_sub_one_of_pos (div_pos (by linarith) hδ)) (by linarith)
  have hLogTermLeScaledTCube : sc.G + pathBound + 2000 * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have h1 : 2000 * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ) ≤ 2000 * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hS₂ (by norm_num)) hLogRatioLeScaledTSq hLogRatioNonneg (by linarith)
    linarith only [h1, hGLeT, htLeCube, hBf, hScalarCondition]
  have hDoubleSumLeTwentyFiveT : 2 * (sc.G + pathRadius + 4) + 2 * δ ≤ 25 * t := by rw [hDeltaDef]; linarith
  obtain ⟨K₃, hKThreeDef⟩ : ∃ K, K = δ ^ 2 / (8 * (25 * t)) := ⟨_, rfl⟩
  have hK₃ : 0 < K₃ := by rw [hKThreeDef]; exact div_pos (pow_pos hδ 2) (by linarith)
  have hScaledKThreeEqDeltaSq : 8 * (25 * t) * K₃ = δ ^ 2 := by rw [hKThreeDef]; field_simp
  have hRatioLeScaledTSq : 2 * (25 * t) / δ ≤ 5000 * t ^ 2 := by
    rw [div_le_iff₀ hδ, hDeltaDef]; linarith only [hTMulOneLeTMulTE]
  have hLogTermSum : (sc.G + pathBound + 2000 * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ)) +
      (sc.G + pathBound + 2000 * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ)) +
      2000 * (25 * t) * (2 * (25 * t) / δ) ≤ 10 ^ 9 * t ^ 3 := by
    have h1 : 2000 * (25 * t) * (2 * (25 * t) / δ) ≤ 2000 * (25 * t) * (5000 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hRatioLeScaledTSq (by linarith)
    linarith only [h1, hLogTermLeScaledTCube, htLeCube, hScalarCondition]
  have hTenPowLeGSq2 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
    norm_num at this ⊢; linarith
  have hOneLeKThreeTFour : 1 ≤ K₃ * t ^ 4 := by
    have : K₃ * t ^ 4 = sc.G ^ 2 * t / 2000000 := by
      rw [hKThreeDef, hDeltaDef, ← hTMulE]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    linarith only [mul_le_mul hTenPowLeGSq2 ht (by norm_num) (by positivity)]
  have hs₃ := ratio_le_one_tenth_of_power_bounds ht (by norm_num) hLogTermSum hOneLeKThreeTFour hΛ
  have key := w.dist_le_of_reductions_close hA hA' hδ hDoubleSumLeTwentyFiveT hDoubleSumLeTwentyFiveT hK₃ sc.ω hMostGoodPrimes (by linarith)
  rw [hScaledKThreeEqDeltaSq, Real.sqrt_sq hδ.le] at key
  rw [hDeltaDef] at key
  linarith

end ZeroEstimates
