/- Reading edition
Derives d ≤ a + δ from d² ≤ a² + δ², then shows that at most good primes local projections
nearly respect box addition, giving a global distance bound for sums.
-/

module
public import P.ZeroEstimates.D.DistanceRecoveryWithCommonSummand

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZetaTheory.RealizationSystem.LocalAdditionEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

private theorem div_mul_le_one_tenth {t c H K Λ : ℝ} (ht : 10 ^ 4 ≤ t) (hc : c ≤ 10 ^ 16) (hH : H ≤ c * t ^ 5)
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
  have hTenPowLeTEleven : (10 : ℝ) ^ 17 ≤ t ^ 11 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 11)
  have hCTFiveBound : c * t ^ 5 ≤ 10 ^ 16 * t ^ 5 := mul_le_mul_of_nonneg_right hc (pow_nonneg hScalarCondition.le 5)
  have hKLambdaPos : 0 < K * Λ := lt_of_lt_of_le (pow_pos hScalarCondition 16) hTSixteenLeKLambda
  rw [div_le_iff₀ hKLambdaPos]
  have : 10 ^ 16 * t ^ 5 * 10 ≤ t ^ 16 := by
    calc 10 ^ 16 * t ^ 5 * 10 = 10 ^ 17 * t ^ 5 := by ring
      _ ≤ t ^ 11 * t ^ 5 := mul_le_mul_of_nonneg_right hTenPowLeTEleven (pow_nonneg hScalarCondition.le 5)
      _ = t ^ 16 := by ring
  nlinarith

private theorem le_add_of_sq_le_sq_add_sq {d a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (h : d ^ 2 ≤ a ^ 2 + δ ^ 2) :
    d ≤ a + δ := by
  by_contra hc
  push_neg at hc
  have h0 : 0 ≤ a + δ := by linarith
  have : (a + δ) ^ 2 < d ^ 2 := by nlinarith
  nlinarith [mul_nonneg ha hδ]

theorem local_boxAdd_estimates (sc : ZeroEstimates.InfiniteDepthScaling) (hω : w.Support2 sc.ω) (hc : w.supportedSet ≤ sc.T) {x x' f f' : w.W.M.F}
    {pathRadius pathBound hAeEq2 : ℝ} (hx : w.PathApproximation x sc.G sc.G sc.e) (hx' : w.PathApproximation x' sc.G sc.G sc.e) (hErrorNonneg19 : f.mean2 = 0)
    (hDet11 : f'.mean2 = 0) (hf : w.PathApproximation f pathRadius pathBound hAeEq2) (hf' : w.PathApproximation f' pathRadius pathBound hAeEq2) (hOneLeRadius3 : 1 ≤ pathRadius)
    (hPathLengthLe : pathRadius ≤ 10 * (sc.G / sc.e)) (hPathBoundNonneg : 0 ≤ pathBound) (hBf : pathBound ≤ 3000 * w.supportedSet * sc.G) :
    sc.ω.ForMostGoodPrimes (3 / 10) fun P =>
      dist (w.reduce2 P (x ⊞₂ f)) (w.reduce2 P x ⊞₂ w.reduce2 P f) ≤ 3 * sc.e + 2 * hAeEq2 ∧
      dist (w.reduce2 P (x' ⊞₂ f')) (w.reduce2 P x' ⊞₂ w.reduce2 P f') ≤ 3 * sc.e + 2 * hAeEq2 ∧
      dist (x ⊞₂ f) (x' ⊞₂ f') ≤ dist (w.reduce2 P (x ⊞₂ f)) (w.reduce2 P (x' ⊞₂ f')) + 5 * sc.e + 4 * hAeEq2 := by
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
  obtain ⟨D, hDEqCard⟩ : ∃ D : ℝ, D = (Fintype.card w.D : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDEqCard]; positivity
  have hDLeCardBound : D ≤ w.supportedSet := by rw [hDEqCard]; exact w.card_index_le_scale
  have hc0 : 0 ≤ w.supportedSet := le_trans hD0 hDLeCardBound
  have hct : w.supportedSet ≤ t := by linarith
  have hDLeT : D ≤ t := le_trans hDLeCardBound hct
  have htLeCube : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg hScalarCondition.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  have hTLeTFour : t ≤ t ^ 4 := by
    have h1 : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ (by linarith)
    calc t = t * 1 := by ring
      _ ≤ t * t ^ 3 := mul_le_mul_of_nonneg_left h1 hScalarCondition.le
      _ = t ^ 4 := by ring
  have hTSqLeTFour : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hContextLeScaledTSq : pathBound ≤ 3000 * t ^ 2 := by
    have : w.supportedSet * sc.G ≤ t * t := mul_le_mul hct hGLeT (by linarith) hScalarCondition.le
    nlinarith only [this, hBf]
  obtain ⟨δ, hDeltaDef⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hDeltaDef]; positivity
  have hδ1 : δ ≤ 1 := by rw [hDeltaDef]; linarith
  have hS1 : sc.G + 2 * δ ≤ 11 * t := by rw [hDeltaDef]; linarith
  have hTermAddDeltaLeElevenT : pathRadius + 2 * δ ≤ 11 * t := by rw [hDeltaDef]; linarith [hTermLeTenT]
  obtain ⟨y₁, z₁, hy₁, hz₁, -, -, -, hm₁⟩ := w.exists_box_sum_approx hx hf hδ hS1 hTermAddDeltaLeElevenT
  obtain ⟨y₂, z₂, hy₂, hz₂, -, -, -, hm₂⟩ := w.exists_box_sum_approx hx' hf' hδ hS1 hTermAddDeltaLeElevenT
  obtain ⟨K₁, hKOneDef⟩ : ∃ K, K = δ ^ 2 / (8 * (11 * t)) := ⟨_, rfl⟩
  have hK₁ : 0 < K₁ := by rw [hKOneDef]; exact div_pos (pow_pos hδ 2) (by linarith)
  have hScaledKOneEqDeltaSq : 8 * (11 * t) * K₁ = δ ^ 2 := by rw [hKOneDef]; field_simp
  have hq : 2 * (11 * t) / δ ≤ 2200 * t ^ 2 := by
    rw [div_le_iff₀ hδ, hDeltaDef]; nlinarith
  have hRatioSumNonneg : 0 ≤ sc.G + pathBound + w.supportedSet * (11 * t) * (2 * (11 * t) / δ) := by
    have : 0 ≤ w.supportedSet * (11 * t) * (2 * (11 * t) / δ) := by positivity
    linarith
  have hH₁ : D * (sc.G + pathBound + w.supportedSet * (11 * t) * (2 * (11 * t) / δ)) ≤ 10 ^ 5 * t ^ 5 := by
    have h1 : w.supportedSet * (11 * t) * (2 * (11 * t) / δ) ≤ t * (11 * t) * (2200 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hct (by linarith)) hq (by positivity) (by positivity)
    have h2 : sc.G + pathBound + w.supportedSet * (11 * t) * (2 * (11 * t) / δ) ≤ 10 ^ 5 * t ^ 4 := by
      nlinarith only [h1, hGLeT, hTLeTFour, hContextLeScaledTSq, hTSqLeTFour, hScalarCondition]
    calc D * (sc.G + pathBound + w.supportedSet * (11 * t) * (2 * (11 * t) / δ)) ≤ t * (10 ^ 5 * t ^ 4) :=
          mul_le_mul hDLeT h2 hRatioSumNonneg hScalarCondition.le
      _ = 10 ^ 5 * t ^ 5 := by ring
  have hOneLeKOneTFour : 1 ≤ K₁ * t ^ 4 := by
    have : K₁ * t ^ 4 = sc.G ^ 2 * t / 880000 := by
      rw [hKOneDef, hDeltaDef, ← hTMulE]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    have hTenPowLeGSq : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
      norm_num at this ⊢; linarith
    linarith only [mul_le_mul hTenPowLeGSq ht (by norm_num) (by positivity)]
  have hs₁ := div_mul_le_one_tenth ht (by norm_num) hH₁ hOneLeKOneTFour hΛ
  obtain ⟨yx, hYxMem, hyx⟩ := id hx
  obtain ⟨yx', hYxPrimeMem, hyx'⟩ := id hx'
  have hOneLeG : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨u, hu, hud, -⟩ := ZeroEstimates.Field.Quantitative2.exists_rat_approx_box_add w hYxMem hErrorNonneg19 hf hδ hδ1 hOneLeG hOneLeRadius3 rfl rfl
  obtain ⟨u', hu', hUPrimeDist, -⟩ := ZeroEstimates.Field.Quantitative2.exists_rat_approx_box_add w hYxPrimeMem hDet11 hf' hδ hδ1 hOneLeG hOneLeRadius3 rfl rfl
  have hA : w.PathApproximation (x ⊞₂ f) (2 * (sc.G + pathRadius + 4))
      (sc.G + pathBound + w.supportedSet * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ)) (sc.e + hAeEq2 + 8 * δ) := by
    refine ⟨u, hu, ?_⟩
    calc dist u (x ⊞₂ f) ≤ dist u (yx ⊞₂ f) + dist (yx ⊞₂ f) (x ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (hAeEq2 + 8 * δ) + (dist yx x + dist f f) := add_le_add hud (dist_box_eq_of_compatible _ _ _ _)
      _ ≤ sc.e + hAeEq2 + 8 * δ := by rw [dist_self]; linarith
  have hA' : w.PathApproximation (x' ⊞₂ f') (2 * (sc.G + pathRadius + 4))
      (sc.G + pathBound + w.supportedSet * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ)) (sc.e + hAeEq2 + 8 * δ) := by
    refine ⟨u', hu', ?_⟩
    calc dist u' (x' ⊞₂ f') ≤ dist u' (yx' ⊞₂ f') + dist (yx' ⊞₂ f') (x' ⊞₂ f') := dist_triangle _ _ _
      _ ≤ (hAeEq2 + 8 * δ) + (dist yx' x' + dist f' f') := add_le_add hUPrimeDist (dist_box_eq_of_compatible _ _ _ _)
      _ ≤ sc.e + hAeEq2 + 8 * δ := by rw [dist_self]; linarith
  have hS₂ : sc.G + pathRadius + 4 ≤ 12 * t := by linarith [hTermLeTenT]
  have hTMulOneLeTMulTE : t * 1 ≤ t * (t * sc.e) := mul_le_mul_of_nonneg_left hOneLeTMulE hScalarCondition.le
  have hLogRatioNonneg : 0 ≤ Real.log (2 * (sc.G + pathRadius + 4) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ, hDeltaDef]; linarith)
  have hLogRatioLeScaledTSq : Real.log (2 * (sc.G + pathRadius + 4) / δ) ≤ 2400 * t ^ 2 :=
    le_trans (Real.log_le_sub_one_of_pos (div_pos (by linarith) hδ))
      (by rw [sub_le_iff_le_add, div_le_iff₀ hδ, hDeltaDef]; nlinarith only [hTMulOneLeTMulTE, hS₂, hScalarCondition, he])
  have hLogSumLeScaledTFour : sc.G + pathBound + w.supportedSet * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ) ≤ 10 ^ 5 * t ^ 4 := by
    have h1 : w.supportedSet * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ) ≤ t * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul (mul_le_mul hct hS₂ (by linarith) hScalarCondition.le) hLogRatioLeScaledTSq hLogRatioNonneg (by positivity)
    nlinarith only [h1, hGLeT, hTLeTFour, hContextLeScaledTSq, hTSqLeTFour, hScalarCondition]
  have hDoubleSumLeTwentyFiveT : 2 * (sc.G + pathRadius + 4) + 2 * δ ≤ 25 * t := by rw [hDeltaDef]; linarith
  obtain ⟨y₃, z₃, hYThreeSpec, hZThreeSpec, -, -, -, hMThreeBound⟩ := w.exists_box_sum_approx hA hA' hδ hDoubleSumLeTwentyFiveT hDoubleSumLeTwentyFiveT
  obtain ⟨K₃, hKThreeDef⟩ : ∃ K, K = δ ^ 2 / (8 * (25 * t)) := ⟨_, rfl⟩
  have hK₃ : 0 < K₃ := by rw [hKThreeDef]; exact div_pos (pow_pos hδ 2) (by linarith)
  have hScaledKThreeEqDeltaSq : 8 * (25 * t) * K₃ = δ ^ 2 := by rw [hKThreeDef]; field_simp
  have hRatioLeScaledTSq : 2 * (25 * t) / δ ≤ 5000 * t ^ 2 := by
    rw [div_le_iff₀ hδ, hDeltaDef]; linarith only [hTMulOneLeTMulTE]
  have hCombinedSumNonneg : 0 ≤ (sc.G + pathBound + w.supportedSet * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ)) +
      (sc.G + pathBound + w.supportedSet * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ)) +
      w.supportedSet * (25 * t) * (2 * (25 * t) / δ) := by
    have h1 : 0 ≤ w.supportedSet * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ) :=
      mul_nonneg (mul_nonneg hc0 (by linarith)) hLogRatioNonneg
    have h2 : 0 ≤ w.supportedSet * (25 * t) * (2 * (25 * t) / δ) := by positivity
    linarith
  have hDMulCombinedSum : D * ((sc.G + pathBound + w.supportedSet * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ)) +
      (sc.G + pathBound + w.supportedSet * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ)) +
      w.supportedSet * (25 * t) * (2 * (25 * t) / δ)) ≤ 10 ^ 6 * t ^ 5 := by
    have h1 : w.supportedSet * (25 * t) * (2 * (25 * t) / δ) ≤ t * (25 * t) * (5000 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hct (by linarith)) hRatioLeScaledTSq (by positivity) (by positivity)
    have h2 : (sc.G + pathBound + w.supportedSet * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ)) +
        (sc.G + pathBound + w.supportedSet * (sc.G + pathRadius + 4) * Real.log (2 * (sc.G + pathRadius + 4) / δ)) +
        w.supportedSet * (25 * t) * (2 * (25 * t) / δ) ≤ 10 ^ 6 * t ^ 4 := by
      nlinarith only [h1, hLogSumLeScaledTFour, hScalarCondition]
    calc _ ≤ t * (10 ^ 6 * t ^ 4) := mul_le_mul hDLeT h2 hCombinedSumNonneg hScalarCondition.le
      _ = 10 ^ 6 * t ^ 5 := by ring
  have hTenPowLeGSq2 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
    norm_num at this ⊢; linarith
  have hOneLeKThreeTFour : 1 ≤ K₃ * t ^ 4 := by
    have : K₃ * t ^ 4 = sc.G ^ 2 * t / 2000000 := by
      rw [hKThreeDef, hDeltaDef, ← hTMulE]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    linarith only [mul_le_mul hTenPowLeGSq2 ht (by norm_num) (by positivity)]
  have hs₃ := div_mul_le_one_tenth ht (by norm_num) hDMulCombinedSum hOneLeKThreeTFour hΛ
  have m₁ := hm₁ sc.ω hω K₁ hK₁
  have m₂ := hm₂ sc.ω hω K₁ hK₁
  have m₃ := hMThreeBound sc.ω hω K₃ hK₃
  rw [← hDEqCard] at m₁ m₂ m₃
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω m₁ (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω m₂ m₃))
    (by linarith) ?_
  rintro P - ⟨⟨hP₁, -⟩, ⟨hP₂, -⟩, ⟨-, hP₃⟩⟩
  rw [hScaledKOneEqDeltaSq] at hP₁ hP₂
  rw [hScaledKThreeEqDeltaSq] at hP₃
  have d₁ := w.reduce_boxAdd_error_of_dist_le P hy₁ hz₁ (c := δ)
    (by have := Real.sqrt_le_sqrt hP₁; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
  have d₂ := w.reduce_boxAdd_error_of_dist_le P hy₂ hz₂ (c := δ)
    (by have := Real.sqrt_le_sqrt hP₂; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
  refine ⟨by linarith, by linarith, ?_⟩
  have hyz : dist y₃ z₃ ≤ dist (w.reduce2 P y₃) (w.reduce2 P z₃) + δ := le_add_of_sq_le_sq_add_sq dist_nonneg hδ.le hP₃
  have r₁ := w.local_map_dist_le P y₃ (x ⊞₂ f)
  have r₂ := w.local_map_dist_le P (x' ⊞₂ f') z₃
  have t₁ := dist_triangle4 (w.reduce2 P y₃) (w.reduce2 P (x ⊞₂ f)) (w.reduce2 P (x' ⊞₂ f')) (w.reduce2 P z₃)
  have t₂ := dist_triangle4 (x ⊞₂ f) y₃ z₃ (x' ⊞₂ f')
  rw [dist_comm (x ⊞₂ f) y₃] at t₂
  rw [dist_comm (x' ⊞₂ f') z₃] at r₂
  linarith

end ZetaTheory.RealizationSystem.LocalAdditionEstimates
