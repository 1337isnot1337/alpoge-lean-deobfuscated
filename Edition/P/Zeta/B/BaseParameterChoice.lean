/- Reading edition
Proves existence of admissible integer parameters N, eq, and eq₁ and auxiliary bounds
satisfying the exponential and logarithmic inequalities required by the base quantitative
estimate. It also produces the scale Θ, the step counts, the radius bound, and the
wide-scale approximation bounds. Warning: eq and eq₁ are dyadic exponents, not
equations.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.E.EventuallyLargeScaleBounds
public import P.Zeta.A.AsymptoticLogExpArithmetic
public import P.Zeta.W.WideScaleParametersAndProductBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

set_option maxHeartbeats 800000 in
theorem choice : ∀ epsilon3 : ℝ, 0 < epsilon3 → ∀ constA : ℝ, ∃ C logBoundCoeff : ℝ, constA ≤ C ∧
    ∀ ϑ h₀ a : ℝ, 0 < ϑ → 0 < h₀ → ∀ C₁ K c₀ : ℕ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧
    ∀ ce : ℕ, 20 ≤ ce → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (constA + 2 * epsilon3) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (sc : InfiniteDepthScaling) (h : ℝ), ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
    ∃ (Θ : ℝ) (kl logTwoSteps powTwoBound R W : ℕ),
      WideScaleApproximationBounds ce C₁ c₀ B x sc h η ((n : ℝ) ^ (-epsilon3)) Θ n ⌈((n : ℝ) ^ (-epsilon3))⁻¹ ^ 2⌉₊ kl logTwoSteps powTwoBound R ∧
      x ≤ Θ ∧ (R : ℝ) ≤ twoFifths h * Θ ^ (C₁ + 1) ∧ Real.log powTwoBound ≤ logBoundCoeff * n * Real.log n ∧
      ((C₁ : ℝ) / (n : ℝ) ^ (-epsilon3)) ^ n * sc.T ^ c₀ ≤ ((2 ^ eq₁ : ℕ) : ℝ) ∧
      ((2 ^ eq₁ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq : ℕ) : ℝ) ∧
      ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ W ∧
      (W : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-epsilon3))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * sc.T ^ c₀ ≤ powTwoBound ∧
      (powTwoBound : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-epsilon3))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
        Real.exp (3 * sc.n * Real.log sc.Y) ∧
      Θ ^ (2 * K) ≤ N ∧ (N : ℝ) ≤ Θ ^ (2 * K + 1) := by
  intro epsilon3 hEpsPos constA
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |constA| + 2 * epsilon3 + 4 := ⟨_, rfl⟩
  have hANonneg : 0 ≤ A := by rw [hA]; linarith [abs_nonneg constA]
  refine ⟨A + 3, A + 7, by rw [hA]; linarith [le_abs_self constA], ?_⟩
  intro ϑ h₀ a hThetaPos hh₀ C₁ K c₀
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = |a| + 2 * epsilon3 + 3 := ⟨_, rfl⟩
  have hThreeLeAOne : 3 ≤ a₁ := by rw [ha₁]; linarith [abs_nonneg a]
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈epsilon3⌉₊ + 2000 :=
    ⟨_, rfl⟩
  obtain ⟨hc1, hca, hcAux, hMemA, hcEstimate, hcConclusion⟩ := AsymptoticArith.constant_c_bounds hEpsPos hANonneg hThreeLeAOne hc
  refine ⟨a₁ * (2 * K + 1), c, hcConclusion, ?_⟩
  intro ce hce B
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogTenPos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hCOneNonneg : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
  have hCOneEpsTermNonneg : 0 ≤ 8 * (C₁ : ℝ) * (2 * epsilon3 + 2) := by positivity
  have hAbsBDivThetaNonneg : 0 ≤ 8 * ((c₀ : ℝ) + 10) * |B| / ϑ := by positivity
  have hEightAbsLogCOneNonneg : 0 ≤ 8 * |Real.log C₁| := by positivity
  have hLogTenDivEpsNonneg : 0 ≤ Real.log 10 / epsilon3 := div_nonneg hLogTenPos.le hEpsPos.le
  have hAAddFiveLogTwoNonneg : 0 ≤ (A + 5) * Real.log 2 := mul_nonneg (by linarith) hL2.le
  have hAbsBNonneg : 0 ≤ |B| := abs_nonneg B
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |B| + epsilon3 + C₁ + (A + 7) + 8 * (C₁ : ℝ) * (2 * epsilon3 + 2) +
      8 * ((c₀ : ℝ) + 10) * |B| / ϑ + 8 * |Real.log C₁| + Real.log 10 / epsilon3 + (A + 5) * Real.log 2 + 10 :=
    ⟨_, rfl⟩
  have hAbsBLeM : |B| ≤ M := by rw [hM]; linarith
  have hEpsLeM : epsilon3 ≤ M := by rw [hM]; linarith
  have hCOneLeM : (C₁ : ℝ) ≤ M := by rw [hM]; linarith
  have hAAddSevenLeM : A + 7 ≤ M := by rw [hM]; linarith
  have hCOneEpsLeM : 8 * (C₁ : ℝ) * (2 * epsilon3 + 2) ≤ M := by rw [hM]; linarith
  have hBDivThetaLeM : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ M := by rw [hM]; linarith
  have hAbsLogCOneLeM : 8 * |Real.log C₁| ≤ M := by rw [hM]; linarith
  have hLogTenDivEpsLeM : Real.log 10 / epsilon3 ≤ M := by rw [hM]; linarith
  have hALogTwoLeM : (A + 5) * Real.log 2 ≤ M := by rw [hM]; linarith
  have hTenLeM : 10 ≤ M := by rw [hM]; linarith
  clear hCOneEpsTermNonneg hAbsBDivThetaNonneg hEightAbsLogCOneNonneg hLogTenDivEpsNonneg hAAddFiveLogTwoNonneg hM
  obtain ⟨x₀, hx₀⟩ := EventualScales.exists_threshold_for_power_log_bounds h₀ ϑ M hh₀ hThetaPos
  refine ⟨x₀, fun x hx η hRpowLeEta hEtaUpper n hn1 hn2 => ?_⟩
  obtain ⟨e1, e2, hXAux, hXEstimate, hXLogBound, hXSqBound⟩ := hx₀ x hx
  have hHundredLeX : (100 : ℝ) ≤ x :=
    ((by norm_num : (100 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans e1
  have hLargeXOrFalse : (10 : ℝ) ^ 5000 ≤ x ∨ False := Or.inl e1
  clear e1 hx₀
  obtain ⟨hLogAux, hLogEstimate⟩ := AsymptoticArith.log_ge_one_and_le hHundredLeX hTenLeM hXLogBound
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hSixteenLeX : (16 : ℝ) ≤ x := by linarith
  have hLogXNonneg : 0 ≤ Real.log x := by linarith
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  obtain ⟨hnPos, hMLeN, hnx, hnAux, hnEstimate, hLogNLeLogX⟩ := AsymptoticArith.dimension_log_bounds hThetaPos hx1 hn1 hn2 hXAux hXEstimate
  obtain ⟨hInvEq, hε0, hEpsAux, hEpsBound3, hEpsEstimate⟩ := AsymptoticArith.eps_power_props hEpsPos hnPos (hLogTenDivEpsLeM.trans hnEstimate)
  set ε : ℝ := (n : ℝ) ^ (-epsilon3) with hε
  have hOneLeLogN : 1 ≤ Real.log n := by linarith
  have hInvEpsLeXPow : ε⁻¹ ≤ x ^ epsilon3 := by rw [hInvEq]; exact Real.rpow_le_rpow hnPos.le hnx hEpsPos.le
  obtain ⟨hKappaAux, hKappaBound4, hKappaLeXPow⟩ := AsymptoticArith.ceil_inv_neg_rpow_sq_bounds hnPos hε0 hEpsBound3 hEpsAux hOneLeLogN hSixteenLeX hInvEpsLeXPow
  set κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊ with hκ
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = x ^ a₁ := ⟨_, rfl⟩
  have hXLeTheta : x ≤ Θ := by rw [hΘ]; simpa using hrp (show (1 : ℝ) ≤ a₁ by linarith)
  have hXSqLeTheta : x ^ 2 ≤ Θ := by rw [hΘ, ← Real.rpow_two]; exact hrp (by linarith)
  have hKappaLeTheta2 : (κ : ℝ) ≤ Θ := hKappaLeXPow.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have hInvEpsLeTheta2 : ε⁻¹ ≤ Θ := hInvEpsLeXPow.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have hNLeTheta : (n : ℝ) ≤ Θ := hnx.trans hXLeTheta
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (n : ℝ) * Real.log n := ⟨_, rfl⟩
  have hEllNonneg : 0 ≤ ℓ := by rw [hℓ]; exact mul_nonneg hnPos.le (by linarith)
  have hLogNLeEll : Real.log n ≤ ℓ := by rw [hℓ]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hALogTwoLeEll : (A + 5) * Real.log 2 ≤ ℓ := by linarith
  have hEllLeNLogX : ℓ ≤ n * Real.log x := by rw [hℓ]; exact mul_le_mul_of_nonneg_left hLogNLeLogX hnPos.le
  have hNThetaLogXLeEll : n * (ϑ * Real.log x) ≤ ℓ := by rw [hℓ]; exact mul_le_mul_of_nonneg_left hnAux hnPos.le
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = ⌈ℓ / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨hu1, hu2⟩ := AsymptoticArith.ceil_log_two_bracket hEllNonneg
  rw [← hu] at hu1 hu2
  obtain ⟨k₁, hk⟩ : ∃ k₁ : ℕ, k₁ = ⌈A⌉₊ := ⟨_, rfl⟩
  have hALeKOne : A ≤ k₁ := by rw [hk]; exact Nat.le_ceil A
  have hKOneLeAAddOne : (k₁ : ℝ) ≤ A + 1 := by rw [hk]; exact (Nat.ceil_lt_add_one hANonneg).le
  have hULogTwoNonneg : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have hOneLeThetaPow : 1 ≤ Θ ^ (2 * K) := one_le_pow₀ (by linarith)
  have hCeilThetaPowLe : (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := by
    have h1 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Θ ^ (2 * K))).le
    have h2 : Θ ^ (2 * K) * 2 ≤ Θ ^ (2 * K) * Θ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ]
    linarith
  refine ⟨⌈Θ ^ (2 * K)⌉₊, k₁ * u + u, k₁ * u, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ ⌈Θ ^ (2 * K)⌉₊ := hOneLeThetaPow.trans (Nat.le_ceil _)
    exact_mod_cast this
  · calc (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := hCeilThetaPowLe
      _ = x ^ (a₁ * (2 * K + 1)) := by
        rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        push_cast
        ring_nf
  · have e : (constA + 2 * epsilon3) * n * Real.log n = (constA + 2 * epsilon3) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul hALeKOne hu1 hEllNonneg (Nat.cast_nonneg _)
    have h2 : (constA + 2 * epsilon3) * ℓ ≤ A * ℓ :=
      mul_le_mul_of_nonneg_right (by rw [hA]; linarith [le_abs_self constA])              hEllNonneg
    push_cast
    linarith
  · have e : (A + 3) * n * Real.log n = (A + 3) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : ((k₁ : ℝ) + 1) * (u * Real.log 2) ≤ (A + 2) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 hULogTwoNonneg (by linarith)
    push_cast
    linarith
  intro sc h hS hs1 hScaleNLe
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc1
  obtain ⟨hOneLeT, hXScale, hTLeH, hOneLeHT, hHTBound, hScalePowerBound, hRpowLe, hScaleEstimate4, hScaleConclusion⟩ := WideScaleSetup.scale_and_log_bounds hx1 hc0 hS
  have hhPos : 0 < h := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLogHTNonneg : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg hOneLeHT
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hEtaPos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hRpowLeEta
  have hEtaLeOneDivFifty : η ≤ 1 / 50 := hEtaUpper.trans e2
  have hInvEtaLeXPowAbsA : η⁻¹ ≤ x ^ |a| := by
    have h1 : η⁻¹ ≤ (x ^ (-a))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hx0 _) hRpowLeEta
    rw [Real.rpow_neg hx0.le, inv_inv] at h1
    exact h1.trans (hrp (le_abs_self a))
  have hLogInvEpsNonneg : 0 ≤ Real.log ε⁻¹ := by rw [hEpsAux]; exact mul_nonneg hEpsPos.le (by linarith)
  have hLogInvEpsLe : Real.log ε⁻¹ ≤ epsilon3 * Real.log x := by rw [hEpsAux]; exact mul_le_mul_of_nonneg_left hLogNLeLogX hEpsPos.le
  obtain ⟨hScaleLogAux, hScaleLogEstimate, hScaleLogBound⟩ := WideScaleSetup.wideScaleParameters_baseGrid hS hhPos hEtaPos hEtaLeOneDivFifty hSixteenLeX hLogAux hEpsPos hEpsLeM hXLogBound hInvEtaLeXPowAbsA hLogInvEpsNonneg hLogInvEpsLe
    hcConclusion hcAux (by rw [ha₁] at hcEstimate; linarith)
  have hBLogXLeAbsBLogX : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hLogXNonneg
  have hAbsBLogXLeMLogX : |B| * Real.log x ≤ M * Real.log x := mul_le_mul_of_nonneg_right hAbsBLeM hLogXNonneg
  have hLogYLeMLogX : Real.log sc.Y ≤ M * Real.log x := by linarith [hS.hLogBound18]
  have hLogHTLeCLogHT : Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) := le_mul_of_one_le_left hLogHTNonneg (by linarith)
  have hLogHTLeAbsBLogX : Real.log (h * sc.T) ≤ |B| * Real.log x := by linarith [hS.hLogBound18]
  have hScaledLogTLeEighth : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ℓ / 8 := by
    have h1 : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ n := hBDivThetaLeM.trans hMLeN
    rw [div_le_iff₀ hThetaPos] at h1
    have h2 : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ((c₀ : ℝ) + 10) * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left (hRpowLe.trans hLogHTLeAbsBLogX) (by positivity)
    have h3 : 8 * ((c₀ : ℝ) + 10) * |B| * Real.log x ≤ n * ϑ * Real.log x := mul_le_mul_of_nonneg_right h1 hLogXNonneg
    linarith
  have hCOneLeN : (C₁ : ℝ) ≤ n := hCOneLeM.trans hMLeN
  have hCLogKappaNLeEighth : (C₁ : ℝ) * Real.log (κ * n) ≤ ℓ / 8 := by
    have h1 : 8 * (C₁ : ℝ) * (2 * epsilon3 + 2) ≤ n := hCOneEpsLeM.trans hMLeN
    have h2 : (C₁ : ℝ) * Real.log (κ * n) ≤ C₁ * ((2 * epsilon3 + 2) * Real.log n) := mul_le_mul_of_nonneg_left hKappaBound4 hCOneNonneg
    have h3 : 8 * (C₁ : ℝ) * (2 * epsilon3 + 2) * Real.log n ≤ n * Real.log n :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    rw [hℓ]
    linarith
  have hCOneLeExpLogN : (C₁ : ℝ) ≤ Real.exp (Real.log n / 8) := by
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · have hCLower5 : (0 : ℝ) < C₁ := by exact_mod_cast h0
      refine AsymptoticArith.le_exp_of_log_le2             hCLower5 ?_
      have := le_abs_self (Real.log C₁)
      linarith
  have hCOnePowNLeExp : (C₁ : ℝ) ^ n ≤ Real.exp (ℓ / 8) := by
    calc (C₁ : ℝ) ^ n ≤ Real.exp (Real.log n / 8) ^ n := pow_le_pow_left₀ hCOneNonneg hCOneLeExpLogN n
      _ = Real.exp (ℓ / 8) := by rw [← Real.exp_nat_mul, hℓ]; congr 1; ring
  have hKappaNPowCOneLeExp : ((κ : ℝ) * n) ^ C₁ ≤ Real.exp (ℓ / 8) :=
    AsymptoticArith.pow_le_exp_of_mul_log_le (by positivity) (by linarith) hCLogKappaNLeEighth
  have hTPowCZeroLeExp : sc.T ^ c₀ ≤ Real.exp (ℓ / 8) := AsymptoticArith.pow_le_exp_of_mul_log_le hTPos.le (by linarith) (by linarith)
  have hTPowTenLeExp : sc.T ^ 10 ≤ Real.exp (ℓ / 8) :=
    AsymptoticArith.pow_le_exp_of_mul_log_le hTPos.le (by linarith)
      (by push_cast; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c₀) hLogTNonneg])
  have hRatioPowLeExp : ∀ k : ℕ, ((C₁ : ℝ) / ε) ^ k ≤ Real.exp (k * ((1 + epsilon3) * Real.log n)) := by
    intro k
    refine AsymptoticArith.pow_le_exp_of_mul_log_le (div_nonneg hCOneNonneg hε0.le)
      (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (by linarith) (by linarith))) ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_div, Real.log_zero]
      exact mul_nonneg (by linarith) (by linarith)
    · have hCLower5 : (0 : ℝ) < C₁ := by exact_mod_cast h0
      rw [div_eq_mul_inv, Real.log_mul   hCLower5.ne' (inv_pos.2 hε0).ne', hEpsAux]
      have := Real.log_le_log hCLower5 hCOneLeN
      linarith
  have hRatioPowNLeExp : ((C₁ : ℝ) / ε) ^ n ≤ Real.exp ((1 + epsilon3) * ℓ) := (hRatioPowLeExp n).trans_eq (by rw [hℓ]; ring_nf)
  have hRatioPowTwoNLeExp : ((C₁ : ℝ) / ε) ^ (2 * n) ≤ Real.exp ((2 + 2 * epsilon3) * ℓ) :=
    (hRatioPowLeExp (2 * n)).trans_eq (by rw [hℓ]; push_cast; ring_nf)
  obtain ⟨hKOneBound, hNLeReal, hTupleAux, hcFour, hcPow, hSixAux, hTupleConclusion⟩ := WideScaleSetup.dyadic_product_bounds hA hEpsPos hEllNonneg hALogTwoLeEll hALeKOne hKOneLeAAddOne hu1 hu2 hRatioPowNLeExp hRatioPowTwoNLeExp
    hCOnePowNLeExp hKappaNPowCOneLeExp hTPowCZeroLeExp hTPowTenLeExp (pow_nonneg (div_nonneg hCOneNonneg hε0.le) _) (by positivity) (by positivity) (pow_nonneg hTPos.le _)
  have hLogPowTwoLeNLogN : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ (A + 7) * n * Real.log n := by
    rw [hNLeReal, Real.log_exp, show (A + 7) * n * Real.log n = (A + 7) * ℓ by rw [hℓ]; ring]
    exact hKOneBound
  have hLogPowTwoLeTheta : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ Θ := by
    rw [hNLeReal, Real.log_exp]
    have h1 : (A + 7) * ℓ ≤ M * ℓ := mul_le_mul_of_nonneg_right hAAddSevenLeM hEllNonneg
    have h2 : ℓ ≤ x * Real.log x := hEllLeNLogX.trans (mul_le_mul_of_nonneg_right hnx hLogXNonneg)
    have h3 : M * ℓ ≤ M * (x * Real.log x) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : 0 ≤ M * Real.log x := mul_nonneg (by linarith) hLogXNonneg
    linarith
  have hScaleNLogYLeXSq : (sc.n : ℝ) * Real.log sc.Y ≤ x ^ 2 :=
    (mul_le_mul hScaleConclusion hLogYLeMLogX hHTBound (by linarith)).trans hXSqBound
  have hXSqLeTRpow : x ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hXRpowCLeT : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.hundred_le_T
    have h1 : (x ^ (c : ℝ)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0 _).le hXRpowCLeT (by norm_num)
    rw [← Real.rpow_mul hx0.le] at h1
    refine le_trans ?_ h1
    rw [← Real.rpow_two]
    exact hrp (by linarith)
  have hELeTNegTwenty : sc.e ≤ sc.T ^ (-20 : ℝ) := by
    rw [hS.eEq, Real.rpow_neg hTPos.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT hce)
  have hThetaPowCZeroLeT : Θ ^ c₀ ≤ sc.T := by
    have hXRpowCLeT : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.hundred_le_T
    rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact (hrp hca).trans hXRpowCLeT
  have hϖ : (twoFifths h : ℝ) = 2 / 5 * h := by rw [twoFifths, Real.coe_toNNReal _ (by linarith)]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈(twoFifths h : ℝ) * Θ ^ C₁⌉₊ := ⟨_, rfl⟩
  have hRLeThetaPowMul : (R : ℝ) ≤ (twoFifths h : ℝ) * Θ ^ (C₁ + 1) := by
    have hOneLeThetaPowCOne : 1 ≤ Θ ^ C₁ := one_le_pow₀ (by linarith)
    have hy : 1 ≤ (twoFifths h : ℝ) * Θ ^ C₁ := by
      rw [hϖ]
      have : (1 : ℝ) ≤ 2 / 5 * h := by linarith [sc.hundred_le_T]
      exact one_le_mul_of_one_le_of_one_le this hOneLeThetaPowCOne
    have h1 : (R : ℝ) ≤ (twoFifths h : ℝ) * Θ ^ C₁ + 1 := by
      rw [hR]; exact (Nat.ceil_lt_add_one (by linarith)).le
    have h2 : (twoFifths h : ℝ) * Θ ^ C₁ * 2 ≤ (twoFifths h : ℝ) * Θ ^ C₁ * Θ :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ, ← mul_assoc]
    linarith
  have hPowerProductLe : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) := by
    have hHTPowLeExpLogY : (h * sc.T) ^ c₀ ≤ Real.exp (Real.log sc.Y) :=
      AsymptoticArith.pow_le_exp_of_mul_log_le (by linarith) hHTBound
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hcConclusion) hLogHTNonneg).trans hScalePowerBound)
    have hAAddEightLogXLeLogY : (A + 8) * Real.log x ≤ Real.log sc.Y := by
      have h1 := mul_le_mul_of_nonneg_right hMemA hLogXNonneg
      linarith
    have hsn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
    have hScaledEllLe : (A + 8) * ℓ ≤ (A + 8) * (n * Real.log x) := mul_le_mul_of_nonneg_left hEllLeNLogX (by linarith)
    have hNScaledLogXLeNLogY : n * ((A + 8) * Real.log x) ≤ n * Real.log sc.Y := mul_le_mul_of_nonneg_left hAAddEightLogXLeLogY hnPos.le
    have hNLogYLeScaleNLogY : (n : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) hHTBound
    have hPowTwoLeExp : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ≤ Real.exp ((A + 7) * ℓ) := by
      rw [hNLeReal]; exact Real.exp_le_exp.2 hKOneBound
    exact WideScaleSetup.prod_four_le_exp_three_mul hANonneg hEllNonneg hPowTwoLeExp hCOnePowNLeExp hKappaNPowCOneLeExp hHTPowLeExpLogY (by positivity) (by positivity)
      (pow_nonneg (by linarith) _) (by linarith) (le_mul_of_one_le_left hHTBound hsn)
  have hParameterBounds : WideScaleApproximationBounds ce C₁ c₀ B x sc h η ε Θ n κ ⌈Real.log ε⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊
      (2 ^ (k₁ * u + u + 2 * u)) R :=
    { scale9 := ZetaTheory.SieveParams.IndexSize.scaleParameters_mono hx1 hcConclusion hS
      hh := hhPos
      hη := hEtaPos
      eta_le_one_div_fifty := hEtaLeOneDivFifty
      wide := hScaleLogAux
      hInput3 := hScaleLogBound
      prime_power_scale_of_bounds := by
        unfold PrimePowerApproximation.isAdmissible2
        exact ⟨hLargeXOrFalse.elim (fun h5 => h5.trans hXScale) False.elim, hScaleNLogYLeXSq.trans hXSqLeTRpow, hELeTNegTwenty⟩
      hGridInvBetaLeTau := hScaleLogEstimate
      hTwoLeN2 := by
        have : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
        omega
      ε_pos := hε0
      epsBound := hEpsEstimate
      hKeyEq := rfl
      m_pos := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
      mLeN := hs1
      hmLeTheta2 := hNLeTheta
      hKappaLeTheta := hKappaLeTheta2
      hInvEpsLeTheta := hInvEpsLeTheta2
      hLogYLeTheta := by linarith
      theta_ge_hundred := by linarith
      hThetaPowBound := hThetaPowCZeroLeT
      hThetaLower3 := by linarith
      hNLogYLeTheta := hScaleNLogYLeXSq.trans hXSqLeTheta
      hLogHTLeTheta := by linarith
      hInvEtaLeTheta := hInvEtaLeXPowAbsA.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith))
      hKTwoEq := rfl
      kl_eq := rfl
      alphaSizeBound := hTupleAux
      hNLeTwoTheta := hLogPowTwoLeTheta
      radiusLower := by rw [hR]; exact Nat.le_ceil _ }
  exact ⟨Θ, ⌈Real.log ε⁻¹ / η⌉₊, ⌈Real.log 2 / η⌉₊, 2 ^ (k₁ * u + u + 2 * u), R, 2 ^ (k₁ * u + u + u), hParameterBounds,
    hXLeTheta, hRLeThetaPowMul, hLogPowTwoLeNLogN, hcFour, hcPow, hSixAux, hTupleConclusion, hPowerProductLe, Nat.le_ceil _, hCeilThetaPowLe⟩

end ZetaTheory.Base
