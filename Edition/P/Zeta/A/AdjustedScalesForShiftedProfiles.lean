/- Reading edition
Uses band approximant existence to construct adjusted scales satisfying shifted
environment and modulus conditions while preserving the underlying families of vanishing
weights.
-/

module
public import P.Zeta.S.StageExponentGrowthConditions
public import P.Zeta.G.GoodModuliForExponentialGridWindows
public import P.Zeta.I.InfiniteDepthScalingAdjustments

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

namespace ShiftedScaleConstruction

theorem profile_scale_of_weak_with_error {c c' ce : ℕ} {B x h : ℝ} {s : InfiniteDepthScaling} (hs : WeakScaleHypotheses c B x s h) (hx : 1 ≤ x) (hcc : c' ≤ c)
    (hh : 1 ≤ h) (h0 : 0 < (s.T ^ ce)⁻¹) (h1 : (s.T ^ ce)⁻¹ ≤ 1 / s.T)
    (h2 : s.τ ≤ ((s.T ^ ce)⁻¹ / s.T) ^ 4) (h3 : (s.G / (s.T ^ ce)⁻¹) ^ 20 ≤ s.ω.Λ)
    (hTauLower2 : s.T * h⁻¹ ≤ s.τ) :
    ProfileScaleHypotheses ce c' B x (s.withError (s.T ^ ce)⁻¹ h0 h1 h2 h3) h := by
  have hOneLeT5 : (1 : ℝ) ≤ s.T := by linarith [s.hundred_le_T]
  have hOneLeG11 : (1 : ℝ) ≤ s.G := by linarith [s.hundred_le_T, s.threshold_le_half]
  have hOneLeHT4 : (1 : ℝ) ≤ h * s.T := one_le_mul_of_one_le_of_one_le hh hOneLeT5
  have hTPowMono : s.T ^ c' ≤ s.T ^ c := pow_le_pow_right₀ hOneLeT5 hcc
  have hTPos : 0 < s.T ^ c' := by positivity
  exact
    { hundred_le_T := (pow_le_pow_right₀ hx hcc).trans hs.hundred_le_T
      scaled_linear_term_le_fourth_pow := hs.scaled_linear_term_le_fourth_pow
      hLowScale := hs.hLowScale
      hPowLeH := hTPowMono.trans hs.hPowLeH
      lamLower := (pow_le_pow_right₀ hOneLeHT4 hcc).trans hs.lamLower
      lambdaLe := (pow_le_pow_right₀ hOneLeHT4 hcc).trans hs.lambdaLe
      lowerBound4 := hs.lowerBound4
      thin := fun P hP => by
        obtain ⟨ha, hb⟩ := hs.thin P hP
        refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
        have hinv := inv_anti₀ hTPos hTPowMono
        show (1 : ℝ) + (s.T ^ c)⁻¹ ≤ 1 + (s.T ^ c')⁻¹
        linarith
      tauLe := hs.tauLe
      hLogBound18 := hs.hLogBound18
      scaleCondition := (pow_le_pow_right₀ hOneLeHT4 hcc).trans hs.scaleCondition
      lambdaLower := (pow_le_pow_right₀ hOneLeG11 hcc).trans hs.lambdaLower
      eEq := rfl
      tauLower := hTauLower2 }

end ShiftedScaleConstruction

theorem exists_adjusted_shifted_scale (hH : BandApproximantExists) : ∃ ceMin2 : ℕ, ∀ ce : ℕ, ceMin2 ≤ ce → ∃ cS c₁ : ℕ,
    ∀ (levelNat jNat K : ℕ), jNat ≤ ce → ∀ (ϑ h₀ a realBound2 : ℝ), 0 < ϑ → (K * jNat + 1 : ℝ) ≤ h₀ →
    ∀ cutBoxAtSix : ℕ, c₁ * (ce + levelNat + jNat + cS + K + ⌈a⌉₊ + ⌈realBound2⌉₊ + ⌈h₀⌉₊ + 1) ≤ cutBoxAtSix →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : Setup2) (sc : InfiniteDepthScaling) (h : ℝ), FinitePlace2 cutBoxAtSix B x sc h → ∀ k₀ : ℤ, 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
    ∃ sc' : InfiniteDepthScaling, sc'.n = n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ sc'.e = (sc.T ^ ce)⁻¹ ∧ PrimePowerApproximation.isAdmissible2 sc' ∧
      (∀ c : ℕ, c ≤ levelNat → ProfileScaleHypotheses ce c B x sc' (h * Real.exp (-(k₀ * η)))) ∧
      x ^ cutBoxAtSix ≤ sc.T ∧ 0 < Real.log sc.Y ∧ Real.log sc.T ≤ Real.log sc.Y ∧ Real.log sc.Y ≤ B * Real.log x ∧
      (∀ c : ℕ, c ≤ jNat → ∀ Θ : ℝ, (n : ℝ) ^ 4 ≤ Θ → Θ ≤ x ^ K → ∀ M : ℕ, (M : ℝ) ≤ x ^ realBound2 →
        ScaleBounds7 c Θ sc' (h * Real.exp (-(k₀ * η))) η M) ∧
      UniformGoodModuli w sc' (h * Real.exp (-(k₀ * η))) η cS ∧
      ∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), IsDecreasingProfile n p → ∀ J : w.VanishingWeights sc q p,
        ∃ J' : w.VanishingWeights sc' q p, J'.Y = J.Y := by
  obtain ⟨minExponent, hS⟩ := good_modulus_of_ratio_le_four hH
  refine ⟨max minExponent 20, fun ce hce => ?_⟩
  have hExponentLeCe : minExponent ≤ ce := le_trans (le_max_left _ _) hce
  have hTwentyLeCe : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨cS, hScaleSpec⟩ := hS ce hExponentLeCe
  refine ⟨cS, 2000, fun levelNat jNat K hCBound ϑ h₀ a realBound2 hComparisonStep hh₀ cutBoxAtSix hLe B => ?_⟩
  obtain ⟨cappedTheta, hCappedThetaDef⟩ : ∃ t : ℝ, t = min ϑ (1 / 20) := ⟨_, rfl⟩
  have hExponentPos2 : 0 < cappedTheta := by rw [hCappedThetaDef]; exact lt_min hComparisonStep (by norm_num)
  have hExponentLeTheta : cappedTheta ≤ ϑ := by rw [hCappedThetaDef]; exact min_le_left _ _
  have hExponentLeTwentieth : cappedTheta ≤ 1 / 20 := by rw [hCappedThetaDef]; exact min_le_right _ _
  have ev : ∀ᶠ x : ℝ in Filter.atTop, (10 : ℝ) ^ 5000 ≤ x ∧ (|B| + 1) * Real.log x ≤ x ^ cappedTheta := by
    refine (Filter.eventually_ge_atTop _).and ?_
    have hB : 0 < |B| + 1 := by positivity
    have ho := (isLittleO_log_rpow_atTop hExponentPos2).def (c := 1 / (|B| + 1)) (by positivity)
    filter_upwards [ho, Filter.eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    calc (|B| + 1) * Real.log x ≤ (|B| + 1) * (1 / (|B| + 1) * x ^ cappedTheta) := by gcongr
      _ = x ^ cappedTheta := by field_simp
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨x₀, fun x hx η hEtaLower hEtaUpper n hn1 hn2 w sc h hs k₀ hk₀ hKZeroAux => ?_⟩
  obtain ⟨hXLarge2, hXAux9⟩ := hx₀ x hx
  have hXLargeUnit : ∀ _u : Unit, (10 : ℝ) ^ 5000 ≤ x := fun _ => hXLarge2
  have hFiftyLeX : 50 ≤ x := le_trans (le_trans (by norm_num : (50 : ℝ) ≤ 10 ^ 2)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hXLarge2
  clear hXLarge2
  have hx1 : 1 ≤ x := le_trans (by norm_num) hFiftyLeX
  have hxpos : 0 < x := lt_of_lt_of_le one_pos hx1
  obtain ⟨c0, rfl⟩ : ∃ c0, cutBoxAtSix = c0 + 1 := ⟨cutBoxAtSix - 1, by omega⟩
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : 0 < sc.T := by linarith
  have hXPowLeT : x ^ (c0 + 1) ≤ sc.T := hs.hundred_le_T
  have hXPowLeT4 : ∀ j : ℕ, j ≤ c0 + 1 → x ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hx1 hj).trans hXPowLeT
  have hXLeT : x ≤ sc.T := by simpa using hXPowLeT4 1 (by omega)
  have hxr : ∀ r : ℝ, r ≤ ((c0 + 1 : ℕ) : ℝ) / 1000 → x ^ r ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro r hr
    have h1 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hXPowLeT (by norm_num)
    have h2 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) = x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
    have h3 : x ^ r ≤ x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hx1 hr
    linarith
  have hh : sc.T ^ (c0 + 1) ≤ h := hs.hPowLeH
  have hOneLeHT4 : sc.T ≤ h := le_trans (le_self_pow₀ hOneLeT5 (by omega)) hh
  have hOneLeH : 1 ≤ h := le_trans hOneLeT5 hOneLeHT4
  have hEtaPos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hEtaLower
  have hK0EtaNonneg : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) hEtaPos.le
  have hKEtaLeOne : (k₀ : ℝ) * η ≤ 1 := (le_abs_self _).trans hKZeroAux
  have hExpNegLeOne : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hThirdLeExpNeg : 1 / 3 ≤ Real.exp (-(k₀ * η)) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-(k₀ * η)) := Real.exp_le_exp.2 (by linarith)
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he1.le
    linarith
  have hScaledHLower : h / 3 ≤ h * Real.exp (-(k₀ * η)) := by
    have := mul_le_mul_of_nonneg_left hThirdLeExpNeg (le_trans zero_le_one hOneLeH)
    linarith
  have hScaledHLe : h * Real.exp (-(k₀ * η)) ≤ h := by
    have := mul_le_mul_of_nonneg_left hExpNegLeOne (le_trans zero_le_one hOneLeH)
    linarith
  have hOneLeScaledH : 1 ≤ h * Real.exp (-(k₀ * η)) := by linarith
  have hOneLeN : 1 ≤ n := by
    have h0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hn1
    exact Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at h0)
  have hOneLeNReal : (1 : ℝ) ≤ n := by exact_mod_cast hOneLeN
  have hnx : (n : ℝ) < x := lt_of_le_of_lt hn2 (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < x) (by norm_num : (0.95 : ℝ) < 1))
  have hnlt : n < sc.n := by
    rw [hs.n_eq]
    have : (n : ℝ) < ⌈x⌉₊ := lt_of_lt_of_le hnx (Nat.le_ceil x)
    exact_mod_cast this
  have hnle : n ≤ sc.n := hnlt.le
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra hNonzero
    rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
    have h1 := sc.ω.weightSum3
    rw [hNonzero, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have hSevenLeP : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.primeGe P hP
  have hPLower := (sc.bounded2 P hP).1
  have hPUpper := (sc.bounded2 P hP).2
  have hSevenLeY : (7 : ℝ) ≤ sc.Y := by linarith
  have hTLeLo : sc.T ≤ sc.lo := by
    have h1 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) hOneLeH
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c0 + 1) :=
      le_self_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT5) (by omega)
    linarith [hs.lamLower]
  have hLogYPos : 0 < Real.log sc.Y := Real.log_pos (by linarith)
  have hLogTLeLogY : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log hTPos (by linarith)
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLogYLeXPow : Real.log sc.Y ≤ x ^ cappedTheta := by
    have : B * Real.log x ≤ (|B| + 1) * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) hLogXNonneg
    linarith [hs.hLogBound18]
  have hXPowLeN : x ^ cappedTheta ≤ n := le_trans (Real.rpow_le_rpow_of_exponent_le hx1 hExponentLeTheta) hn1
  have hLogYLeN : Real.log sc.Y ≤ n := le_trans hLogYLeXPow hXPowLeN
  have hNLogYLeTPow : (n : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (n : ℝ) * Real.log sc.Y ≤ x ^ (0.95 : ℝ) * x ^ cappedTheta :=
      mul_le_mul hn2 hLogYLeXPow hLogYPos.le (by positivity)
    have h2 : x ^ (0.95 : ℝ) * x ^ cappedTheta ≤ x ^ (1 : ℝ) := by
      rw [← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num at hExponentLeTwentieth ⊢; linarith)
    have hTwoThousandLeSucc : (2000 : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2000 ≤ c0 + 1)
    have h3 := hxr 1 (by linarith)
    rw [Real.rpow_one] at h2 h3
    linarith
  have hD := hs.chain_of_normal hx1 hScaledHLower hScaledHLe n hOneLeN hnle
  have h0 : 0 < ((sc.truncateDepth n hOneLeN hnle).quarterTau.T ^ ce)⁻¹ := inv_pos.2 (pow_pos hTPos _)
  have h1 : ((sc.truncateDepth n hOneLeN hnle).quarterTau.T ^ ce)⁻¹ ≤ 1 / (sc.truncateDepth n hOneLeN hnle).quarterTau.T := by
    show (sc.T ^ ce)⁻¹ ≤ 1 / sc.T
    rw [one_div]; exact inv_anti₀ hTPos (le_self_pow₀ hOneLeT5 (by omega))
  have hee : sc.e ≤ (sc.T ^ ce)⁻¹ :=
    hs.power_bound.trans (inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT5 (by omega)))
  have h2 : (sc.truncateDepth n hOneLeN hnle).quarterTau.τ ≤
      (((sc.truncateDepth n hOneLeN hnle).quarterTau.T ^ ce)⁻¹ / (sc.truncateDepth n hOneLeN hnle).quarterTau.T) ^ 4 := by
    show sc.τ / 2 / 2 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4
    have hτ := sc.tauBound2
    have hErrorBound := sc.tauPos
    have h4 : (sc.e / sc.T) ^ 4 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos.le) (div_le_div_of_nonneg_right hee hTPos.le) 4
    linarith
  have h3 : ((sc.truncateDepth n hOneLeN hnle).quarterTau.G / ((sc.truncateDepth n hOneLeN hnle).quarterTau.T ^ ce)⁻¹) ^ 20 ≤
      (sc.truncateDepth n hOneLeN hnle).quarterTau.ω.Λ := by
    show (sc.G / (sc.T ^ ce)⁻¹) ^ 20 ≤ sc.ω.Λ
    have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
    have hOneLeG11 : (1 : ℝ) ≤ sc.G := by linarith
    calc (sc.G / (sc.T ^ ce)⁻¹) ^ 20 = (sc.G * sc.T ^ ce) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G * sc.G ^ ce) ^ 20 := by gcongr
      _ = sc.G ^ (20 * (ce + 1)) := by ring
      _ ≤ sc.G ^ (c0 + 1) := pow_le_pow_right₀ hOneLeG11 (by omega)
      _ ≤ sc.ω.Λ := hs.lambdaLower
  have hE : ∀ c : ℕ, c ≤ c0 → ProfileScaleHypotheses ce c B x ((sc.truncateDepth n hOneLeN hnle).quarterTau.withError _ h0 h1 h2 h3)
      (h * Real.exp (-(k₀ * η))) := fun c hc => ShiftedScaleConstruction.profile_scale_of_weak_with_error hD hx1 hc hOneLeScaledH h0 h1 h2 h3 (hs.scale_div_le_quarter_tau hScaledHLower)
  have hDerivedCondition : PrimePowerApproximation.isAdmissible2 ((sc.truncateDepth n hOneLeN hnle).quarterTau.withError _ h0 h1 h2 h3) := by
    refine ⟨by exact le_trans (hXLargeUnit ()) hXLeT, hNLogYLeTPow, ?_⟩
    show (sc.T ^ ce)⁻¹ ≤ sc.T ^ (-20 : ℝ)
    rw [Real.rpow_neg hTPos.le]; norm_cast
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 hTwentyLeCe)
  refine ⟨(sc.truncateDepth n hOneLeN hnle).quarterTau.withError _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, hDerivedCondition,
    fun c hc => hE c (by omega), hXPowLeT, hLogYPos, hLogTLeLogY, hs.hLogBound18, ?_, ?_, ?_⟩
  · intro c hc Θ hNFourthLeTheta hThetaUpper M hM
    have hExponentSpec := hE c (by omega)
    have hNLeTheta : (n : ℝ) ≤ Θ := le_trans (le_self_pow₀ hOneLeNReal (by norm_num) : (n : ℝ) ≤ (n : ℝ) ^ 4) hNFourthLeTheta
    have hThetaPos : 0 < Θ := by linarith
    have hProductAddOneLe : ((K * jNat : ℕ) : ℝ) + 1 ≤ h₀ := by push_cast; linarith
    have hProductLeCeil2 : K * jNat ≤ ⌈h₀⌉₊ := by
      have : ((K * jNat : ℕ) : ℝ) ≤ ⌈h₀⌉₊ := by linarith [Nat.le_ceil h₀]
      exact_mod_cast this
    have hKc : K * c ≤ K * jNat := Nat.mul_le_mul_left K hc
    have hKcLeSucc : K * c ≤ c0 + 1 := by omega
    have hKcLeHZero : ((K * c : ℕ) : ℝ) ≤ h₀ := by
      have : ((K * c : ℕ) : ℝ) ≤ ((K * jNat : ℕ) : ℝ) := by exact_mod_cast hKc
      linarith
    refine
      { prime_power_scale_of_bounds := hDerivedCondition
        power_bound := ?_
        hLowScale := hExponentSpec.hLowScale
        lamLower := hExponentSpec.lamLower
        lambdaLe := hExponentSpec.lambdaLe
        lowerBound4 := hExponentSpec.lowerBound4
        thin := hExponentSpec.thin
        tauLe := hExponentSpec.tauLe
        scaleCondition := hExponentSpec.scaleCondition
        powerBound2 := ?_
        threshold_le_half := hExponentSpec.hPowLeH
        hMLePow := ?_
        etaPos := hEtaPos
        etaLe := ?_
        log_square_le_of_size := ?_
        nLe := ?_
        secondUpperBound := ?_
        rpowEq := ?_
        lambdaLower2 := hExponentSpec.lambdaLower }
    · show (sc.T ^ ce)⁻¹ ≤ (sc.T ^ c)⁻¹
      exact inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT5 (by omega))
    · show Θ ^ c ≤ sc.T
      calc Θ ^ c ≤ (x ^ K) ^ c := pow_le_pow_left₀ hThetaPos.le hThetaUpper c
        _ = x ^ (K * c) := by rw [← pow_mul]
        _ ≤ sc.T := hXPowLeT4 _ hKcLeSucc
    · show (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
      refine le_trans hM (hxr realBound2 ?_)
      have h1 : realBound2 ≤ ⌈realBound2⌉₊ := Nat.le_ceil realBound2
      have h2 : ((1000 * ⌈realBound2⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1000 * ⌈realBound2⌉₊ ≤ c0 + 1)
      push_cast at h2 ⊢
      linarith
    · show η ≤ Θ ^ (-(c : ℝ))
      calc η ≤ x ^ (-h₀) := hEtaUpper
        _ ≤ x ^ (-((K * c : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = (x ^ K) ^ (-(c : ℝ)) := by
          rw [← Real.rpow_natCast x K, ← Real.rpow_mul hxpos.le]; push_cast; ring_nf
        _ ≤ Θ ^ (-(c : ℝ)) := Real.rpow_le_rpow_of_nonpos hThetaPos hThetaUpper (by simp)
    · show Real.log sc.T ≤ Θ
      linarith
    · show Real.log sc.Y ≤ Θ
      linarith
    · show (n : ℝ) * Real.log sc.Y ≤ Θ
      have h1 := mul_le_mul_of_nonneg_left hLogYLeN (by positivity : (0 : ℝ) ≤ n)
      have h2 : (n : ℝ) * n ≤ (n : ℝ) ^ 4 := by
        calc (n : ℝ) * n = (n : ℝ) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hOneLeNReal (by norm_num)
      linarith
    · show sc.T ^ (-(1 / 2 : ℝ)) ≤ η
      have ha : a ≤ ⌈a⌉₊ := Nat.le_ceil a
      have hTwoCeilALeSucc : ((2 * ⌈a⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * ⌈a⌉₊ ≤ c0 + 1)
      push_cast at hTwoCeilALeSucc
      calc sc.T ^ (-(1 / 2 : ℝ)) ≤ (x ^ (c0 + 1)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hXPowLeT (by norm_num)
        _ = x ^ (-(((c0 + 1 : ℕ) : ℝ) / 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
        _ ≤ x ^ (-a) := Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
        _ ≤ η := hEtaLower
  · intro m hm lo U hlo hU
    have hECs := hE cS (by omega)
    have hOneLeHZero : 1 ≤ h₀ := by
      have : (0 : ℝ) ≤ (K : ℝ) * jNat := by positivity
      linarith
    have hEtaLeOneDivFifty : η ≤ 1 / 50 := by
      calc η ≤ x ^ (-h₀) := hEtaUpper
        _ ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x⁻¹ := Real.rpow_neg_one x
        _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) hFiftyLeX
    have hLogOnePointEightPos : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
    have hLogOnePointEightLeOne : Real.log 1.8 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8); linarith
    have hw0 : (0 : ℤ) ≤ topScaleIndex η := Int.ceil_nonneg (div_nonneg hLogOnePointEightPos.le hEtaPos.le)
    have hCeilLogDivEtaLt : (topScaleIndex η : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
    have hCeilMulEtaLe : (topScaleIndex η : ℝ) * η ≤ Real.log 1.8 + η := by
      have := mul_le_mul_of_nonneg_right hCeilLogDivEtaLt.le hEtaPos.le
      rw [add_mul, div_mul_cancel₀ _ hEtaPos.ne', one_mul] at this
      exact this
    have hExpCeilMulEtaLeFour : Real.exp ((topScaleIndex η : ℝ) * η) ≤ 4 := by
      have h2 : η ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc Real.exp ((topScaleIndex η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) := Real.exp_le_exp.2 (by linarith)
        _ = 1.8 * 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        _ ≤ 4 := by norm_num
    have hInvEtaLe2 : η⁻¹ ≤ x ^ a := by
      have := inv_anti₀ (Real.rpow_pos_of_pos hxpos _) hEtaLower
      rwa [Real.rpow_neg hxpos.le, inv_inv] at this
    have hCeilLogDivEtaLeT : (topScaleIndex η : ℝ) ≤ sc.T := by
      have h1 : x ^ a ≤ x ^ ⌈a⌉₊ := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a)
      have h2 : x ^ ⌈a⌉₊ + 1 ≤ x ^ (⌈a⌉₊ + 1) := by
        have hp := one_le_pow₀ (M₀ := ℝ) hx1 (n := ⌈a⌉₊)
        have hp2 : x ^ ⌈a⌉₊ * 2 ≤ x ^ ⌈a⌉₊ * x :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rw [pow_succ]; linarith
      have h3 := hXPowLeT4 (⌈a⌉₊ + 1) (by omega)
      have h4 : Real.log 1.8 / η ≤ η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 hEtaPos.le) hLogOnePointEightLeOne
      linarith
    refine hScaleSpec cS le_rfl B x w _ _ η m 0 (topScaleIndex η) lo U hECs hDerivedCondition hEtaPos hEtaLeOneDivFifty hw0 ?_ ?_ ?_ ?_ ?_ hm hlo hU
    · simpa using hExpCeilMulEtaLeFour
    · simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact hOneLeT5
    · simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hD.hLowScale
    · show Real.exp ((topScaleIndex η : ℝ) * η) ≤ sc.T
      linarith
    · push_cast; simp only [sub_zero]; exact hCeilLogDivEtaLeT
  · intro q _ p hp J
    obtain ⟨modifiedJ, hJ1⟩ := J.exists_weights_truncate_quarter w n hOneLeN hnlt hp (by linarith)
    obtain ⟨rescaledJ, hJ2⟩ := Setup2.VanishingWeights.of_le_params w modifiedJ (sc' := (sc.truncateDepth n hOneLeN hnle).quarterTau.withError _ h0 h1 h2 h3)
      rfl rfl rfl rfl le_rfl hee le_rfl le_rfl modifiedJ.hat
    exact ⟨rescaledJ, hJ2.trans hJ1⟩

end ZetaTheory.ProfileFamilyConstruction
