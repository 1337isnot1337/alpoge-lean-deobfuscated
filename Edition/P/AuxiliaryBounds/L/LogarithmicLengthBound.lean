/- Reading edition
Shows that for fixed parameters there are constants D and m0 such that for every m beyond
m0 a structure exists whose length is at most D log m.
-/

module
public import P.AuxiliaryBounds.B.BandApproximantHypotheses
public import P.AuxiliaryBounds.P.PrimeWeightingExistence
public import P.ZeroEstimates.E.ExponentialGridParameterChoice
public import P.ZeroEstimates.L.LogPowerEventualLinearBound
public import P.AuxiliaryBounds.E.ElementaryPowerBoundsForScales
public import P.AuxiliaryBounds.C.CoupledDepthScalingData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory

set_option maxHeartbeats 800000 in
theorem exists_log_length_bound (c c' growthExponent3 cH : ℕ) (hc : 1 ≤ c) :
    ∃ D : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∃ P : CoupledDepthScaling c c' growthExponent3 cH m, P.ℓ ≤ D * Real.log m := by
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = c + c' + 3 := ⟨_, rfl⟩
  obtain ⟨scaleExponent, hScaleExponentDef⟩ : ∃ n : ℕ, n = 2 * a + 6 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c' + growthExponent3 + 1 := ⟨_, rfl⟩
  obtain ⟨powerBound, hPowerBoundDef⟩ : ∃ n : ℕ, n = 4 * (A + 1) + A * cH + c' * growthExponent3 + c' + growthExponent3 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (powerBound + A) * (c' + growthExponent3 + cH) := ⟨_, rfl⟩
  obtain ⟨globalExponent, hBg⟩ : ∃ n : ℕ, n = W + powerBound + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨Z, hZDef⟩ : ∃ n : ℕ, n = A * cH + A := ⟨_, rfl⟩
  obtain ⟨loExponent, hLoExponentDef⟩ : ∃ n : ℕ, n = (globalExponent + A) * 20 + Z + 1 := ⟨_, rfl⟩
  obtain ⟨combinedExponent, hCombinedExponentDef⟩ : ∃ n : ℕ, n = loExponent + 1 + W := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ n : ℕ, n = scaleExponent * combinedExponent := ⟨_, rfl⟩
  obtain ⟨b, hBDef⟩ : ∃ n : ℕ, n = scaleExponent * W := ⟨_, rfl⟩
  obtain ⟨kCoeff, hKC⟩ : ∃ n : ℕ, n = 4 * M + b + 4 := ⟨_, rfl⟩
  obtain ⟨lowerBound, hLowerBoundDef⟩ : ∃ n : ℕ, n = scaleExponent * (loExponent + 1) + kCoeff * (a + 1) + M + b + a + 3 := ⟨_, rfl⟩
  have hSuccMulCPrimeLeW : (powerBound + 1) * c' ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have hSuccMulFactorLeW : (powerBound + 1) * growthExponent3 ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have hAddAMulCHLeW : (powerBound + A) * cH ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have hScaleExponentLeLowerBound : scaleExponent ≤ lowerBound := le_trans (Nat.le_mul_of_pos_right scaleExponent (by omega : 0 < loExponent + 1)) (by omega)
  have hA1 : 1 ≤ A := by omega
  obtain ⟨x₀, hx₀⟩ := exists_primeWeighting_with_box_bound
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 ((eventually_mul_log_pow_le_self (lowerBound : ℝ) c).and
    (Filter.eventually_ge_atTop (⌈x₀⌉₊ + 8 * c + c' + 200)))
  refine ⟨lowerBound, m₀, fun m hm => ?_⟩
  obtain ⟨hlc, hmN⟩ := hm₀ m hm
  have hTwoHundredLeM : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have hXZeroLeM : x₀ ≤ m := (Nat.le_ceil x₀).trans (by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ m))
  have hEightCLeM : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have hCPrimeLeM2 : c' ≤ m := by omega
  have hu1 : (1 : ℝ) ≤ m := by linarith
  have hu0 : (0 : ℝ) < m := by linarith
  have hOneLeMPow : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have hMPowPos : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have hMPowMono : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ scaleExponent := ⟨_, rfl⟩
  have hOneLeT : 1 ≤ T := by rw [hT]; exact hOneLeMPow scaleExponent
  have hTPos2 : 0 < T := by linarith
  have hTPowMono : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ hOneLeT h
  have hTPowPos : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos hTPos2 n
  have hOneLeTPow3 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ hOneLeT
  have hMPowLeT : ∀ n : ℕ, n ≤ scaleExponent → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact hMPowMono n scaleExponent h
  have hMMulMEqSq : (m : ℝ) * m = (m : ℝ) ^ 2 := by ring
  have hMLeT : (m : ℝ) ≤ T := by simpa using hMPowLeT 1 (by omega)
  have hTwoHundredLeT : 200 ≤ T := by linarith
  have hMSqLeT : (m : ℝ) ^ 2 ≤ T := hMPowLeT 2 (by omega)
  have hMCubeLeT : (m : ℝ) ^ 3 ≤ T := hMPowLeT 3 (by omega)
  have hTwoMLeT : 2 * (m : ℝ) ≤ T := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) hu0.le
    linarith
  have hTLeTPow : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by simpa using hTPowMono 1 n h
  obtain ⟨q, hqp, hMPowLtQNat, hQLeTwoMPowNat⟩ := Nat.exists_prime_lt_and_le_two_mul (m ^ a) (pow_ne_zero _ (by omega))
  have hMPowLtQ : (m : ℝ) ^ a < q := by exact_mod_cast hMPowLtQNat
  have hQLeTwoMPow : (q : ℝ) ≤ 2 * (m : ℝ) ^ a := by exact_mod_cast hQLeTwoMPowNat
  have hQPos : (0 : ℝ) < q := lt_trans (hMPowPos a) hMPowLtQ
  have hua : (m : ℝ) ≤ (m : ℝ) ^ a := by simpa using hMPowMono 1 a (by omega)
  have hMLeQ : (m : ℝ) ≤ q := hua.trans hMPowLtQ.le
  have hQLeMPowSucc : (q : ℝ) ≤ (m : ℝ) ^ (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) (hMPowPos a).le
    rw [pow_succ]; linarith
  have hQLeT : (q : ℝ) ≤ T := hQLeMPowSucc.trans (hMPowLeT _ (by omega))
  have hOneLeQ : (1 : ℝ) ≤ q := by linarith
  have hQPowMono : ∀ i j : ℕ, i ≤ j → (q : ℝ) ^ i ≤ (q : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hOneLeQ h
  have hq3 : Real.exp 1 ≤ q := by have := Real.exp_one_lt_d9; linarith
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hLogQLeMulLogM : Real.log q ≤ ((a + 1 : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log hQPos hQLeMPowSucc
    rwa [Real.log_pow] at this
  have hOneLeLogM : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  obtain ⟨η, L, K, hEta, hEtaBound, hLCondition, hKCondition, hVAux, hLogQBound, hVrBound, hTwoLeVr, hKL, htop, hExpKEtaLeMPow, hKLeMPow⟩ :=
    exists_exp_grid_parameters c c' a (by omega) (by omega) hTwoHundredLeM hTwoMLeT hMPowLtQ hQLeTwoMPow
  have hExpLEtaPos : 0 < Real.exp (L * η) := Real.exp_pos _
  have hExpLEtaLeQ : Real.exp (L * η) ≤ q := by
    have h1 : (1 : ℝ) - 1 / T ≤ 1 := by have : 0 < 1 / T := one_div_pos.2 hTPos2; linarith
    have := mul_le_mul_of_nonneg_left h1 hQPos.le
    linarith
  have hExpLEtaLeT : Real.exp (L * η) ≤ T := hExpLEtaLeQ.trans hQLeT
  have hKLeT : (K : ℝ) ≤ T := hKLeMPow.trans (hMPowLeT _ (by omega))
  have hExpKEtaLeT : Real.exp (K * η) ≤ T := hExpKEtaLeMPow.trans (hMPowLeT _ (by omega))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (lowerBound : ℝ) * Real.log m := ⟨_, rfl⟩
  have hNMulLogMLeEll : ∀ N : ℕ, N ≤ lowerBound → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  have hNLeEll : ∀ N : ℕ, N ≤ lowerBound → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) hOneLeLogM).trans (hNMulLogMLeEll N h)
  have hTwoLeEll2 : 2 ≤ ℓ := by have := hNLeEll 2 (by omega); push_cast at this; linarith
  have hOneLeEll : 1 ≤ ℓ := by linarith
  have hEllNonneg : 0 ≤ ℓ := by linarith
  have hMAddBAddOneLeEll : (M : ℝ) + b + 1 ≤ ℓ := by have := hNLeEll (M + b + 1) (by omega); push_cast at this; linarith
  have hEllPowLeM : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have hEllLePow : ℓ ≤ ℓ ^ c := le_self_pow₀ hOneLeEll (by omega)
  have hEllLeM : ℓ ≤ m := hEllLePow.trans hEllPowLeM
  have hEllPowNonneg : 0 ≤ ℓ ^ c := pow_nonneg hEllNonneg c
  have hLogQLeEll : Real.log q ≤ ℓ := hLogQLeMulLogM.trans (hNMulLogMLeEll _ (by omega))
  have hLogTLeEll2 : Real.log T ≤ ℓ := by rw [hT, Real.log_pow]; exact hNMulLogMLeEll scaleExponent hScaleExponentLeLowerBound
  have hTPowFactorization : T ^ loExponent = T ^ ((globalExponent + A) * 20) * T ^ Z * T := by rw [hLoExponentDef, pow_succ, pow_add]
  have hxx : 4 / (T ^ Z)⁻¹ + 8 ≤ T ^ loExponent := by
    rw [div_inv_eq_mul, hTPowFactorization]
    have h3 : T ^ Z * 200 ≤ T ^ Z * T := mul_le_mul_of_nonneg_left hTwoHundredLeT (hTPowPos Z).le
    have h4 := mul_le_mul_of_nonneg_right (hOneLeTPow3 ((globalExponent + A) * 20)) (mul_pos (hTPowPos Z) hTPos2).le
    have h5 := hOneLeTPow3 Z
    linarith
  obtain ⟨ω, lo, hOneLeLo, hLoSqBound, hThin, hOmegaCondition, hΛ⟩ :=
    hx₀ (T ^ loExponent) (hXZeroLeM.trans (hMLeT.trans (hTLeTPow loExponent (by omega)))) (T ^ Z)⁻¹
      (inv_pos.2 (hTPowPos Z)) (inv_le_one_of_one_le₀ (hOneLeTPow3 Z)) hxx
  have hTPowLeLo : T ^ globalExponent ≤ (lo : ℝ) := by
    have h1 := hTPowMono (globalExponent + 1) loExponent (by omega)
    rw [pow_succ] at h1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ T) (hTPowPos globalExponent).le
    have h3 := hOneLeTPow3 globalExponent
    linarith
  have hOneLeLoReal : (1 : ℝ) ≤ lo := (hOneLeTPow3 globalExponent).trans hTPowLeLo
  have hTwoLoLeTPowSucc : 2 * (lo : ℝ) ≤ T ^ (loExponent + 1) := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (by linarith : (8 : ℝ) ≤ T) (hTPowPos loExponent).le
    linarith
  have hLogTwoLoLeEll : Real.log (2 * (lo : ℝ)) ≤ ℓ := by
    have h1 : Real.log (2 * (lo : ℝ)) ≤ Real.log (T ^ (loExponent + 1)) := Real.log_le_log (by linarith) hTwoLoLeTPowSucc
    rw [hT, ← pow_mul, Real.log_pow] at h1
    exact h1.trans (hNMulLogMLeEll _ (by omega))
  have hTPowLeLambda : T ^ ((globalExponent + A) * 20) ≤ ω.Λ := by
    have hz := (hTPowPos Z).ne'
    have e1 : (T ^ Z)⁻¹ * T ^ loExponent / 40 = T ^ ((globalExponent + A) * 20) * T * ((T ^ Z)⁻¹ * T ^ Z) / 40 := by
      rw [hTPowFactorization]; ring
    rw [inv_mul_cancel₀ hz, mul_one] at e1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (40 : ℝ) ≤ T) (hTPowPos ((globalExponent + A) * 20)).le
    linarith
  have hP1 : (T ^ powerBound * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact hTPowMono _ _ hSuccMulCPrimeLeW
  have hP2 : (T ^ powerBound * T) ^ growthExponent3 ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact hTPowMono _ _ hSuccMulFactorLeW
  have hProductPowCHLeTPowW : (T ^ powerBound * T ^ A) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact hTPowMono _ _ hAddAMulCHLeW
  have hTPowWLeTPowGlobal : T ^ W ≤ T ^ globalExponent := hTPowMono _ _ (by omega)
  have hTPowWLeLo : T ^ W ≤ (lo : ℝ) := hTPowWLeTPowGlobal.trans hTPowLeLo
  have hTPowWLeLambda : T ^ W ≤ ω.Λ := hTPowWLeTPowGlobal.trans ((hTPowMono _ _ (by omega)).trans hTPowLeLambda)
  have hOneLeTPowW : 1 ≤ T ^ W := hOneLeTPow3 W
  have hTPowEqMPow : T ^ combinedExponent = (m : ℝ) ^ M := by rw [hT, ← pow_mul, hM]
  have hTwoLoMulLeQPowM : ∀ X : ℝ, 0 ≤ X → X ≤ T ^ W → 2 * (lo : ℝ) * X ≤ (q : ℝ) ^ M := fun X hXNonneg7 hX =>
    mul_le_pow_of_T_pow_eq hOneLeT hu0.le hMLeQ hTwoLoLeTPowSucc (by rw [← hCombinedExponentDef, hTPowEqMPow]) hXNonneg7 hX
  obtain ⟨totalExponent, hTotalExponentDef⟩ : ∃ n : ℕ, n = M + ⌈ℓ ^ c⌉₊ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ n : ℕ, n = M * (2 * m + 1) + 2 * m + totalExponent + b := ⟨_, rfl⟩
  have hLargePowerEstimate : ∀ X : ℝ, 0 ≤ X → X ≤ (T ^ W) ^ (2 * m + 1) →
      (2 * (lo : ℝ)) ^ (2 * m) * X ≤ (q : ℝ) ^ k := fun X hXNonneg7 hX =>
    pow_mul_le_pow_of_T_pow_eq hOneLeT hu0.le hMLeQ hOneLeQ (by linarith) hTwoLoLeTPowSucc (by rw [← hCombinedExponentDef, hTPowEqMPow]) hXNonneg7 hX (by omega)
  have hProductPowLeQPowB : (T ^ powerBound * T) ^ growthExponent3 ≤ (q : ℝ) ^ b := by
    calc (T ^ powerBound * T) ^ growthExponent3 ≤ T ^ W := hP2
      _ = (m : ℝ) ^ b := by rw [hT, ← pow_mul, hBDef]
      _ ≤ (q : ℝ) ^ b := pow_le_pow_left₀ hu0.le hMLeQ b
  have hExpEllPowLeQPowCeil : Real.exp (ℓ ^ c) ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := by
    calc Real.exp (ℓ ^ c) ≤ Real.exp (⌈ℓ ^ c⌉₊ : ℝ) := Real.exp_le_exp.2 (Nat.le_ceil _)
      _ = Real.exp 1 ^ ⌈ℓ ^ c⌉₊ := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le hq3 _
  have hceil : (⌈ℓ ^ c⌉₊ : ℝ) < ℓ ^ c + 1 := Nat.ceil_lt_add_one hEllPowNonneg
  have hKLeCoeffMulM : (k : ℝ) ≤ (kCoeff : ℝ) * m := by
    rw [hk, hTotalExponentDef, hKC]
    push_cast
    have h1 : ((2 * M + b + 1 : ℕ) : ℝ) ≤ ((2 * M + b + 1 : ℕ) : ℝ) * m :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    push_cast at h1
    linarith
  have hKLogQLeMEllSq : (k : ℝ) * Real.log q ≤ (m : ℝ) * ℓ ^ 2 := by
    calc (k : ℝ) * Real.log q ≤ ((kCoeff : ℝ) * m) * (((a + 1 : ℕ) : ℝ) * Real.log m) :=
          mul_le_mul hKLeCoeffMulM hLogQLeMulLogM hLogQNonneg (by positivity)
      _ = (m : ℝ) * (((kCoeff * (a + 1) : ℕ) : ℝ) * Real.log m) := by push_cast; ring
      _ ≤ (m : ℝ) * ℓ := mul_le_mul_of_nonneg_left (hNMulLogMLeEll _ (by omega)) hu0.le
      _ ≤ (m : ℝ) * ℓ ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hOneLeEll (by norm_num)) hu0.le
  have hKLogQLeT : (k : ℝ) * Real.log q ≤ T := by
    have h1 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hEllNonneg hEllLeM 2
    have h2 := mul_le_mul_of_nonneg_left h1 hu0.le
    have h3 : (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ 3 := by ring
    linarith only [hKLogQLeMEllSq, h2, h3, hMCubeLeT]
  have hnb : ((totalExponent + b : ℕ) : ℝ) * Real.log q ≤ ℓ ^ (c + 2) := by
    have h1 : ((totalExponent + b : ℕ) : ℝ) ≤ ℓ * ℓ ^ c := by
      rw [hTotalExponentDef]; push_cast
      have := mul_le_mul_of_nonneg_right hTwoLeEll2 hEllPowNonneg
      linarith
    calc ((totalExponent + b : ℕ) : ℝ) * Real.log q ≤ (ℓ * ℓ ^ c) * ℓ :=
          mul_le_mul h1 hLogQLeEll hLogQNonneg (mul_nonneg hEllNonneg hEllPowNonneg)
      _ = ℓ ^ (c + 2) := by ring
  have hExpLEtaLeTwoMPow : Real.exp (L * η) ≤ 2 * (m : ℝ) ^ a := hExpLEtaLeQ.trans hQLeTwoMPow
  have hPowerBoundEstimate := (polynomial_terms_le_T_pow (c := c) (c' := c') (powerBound := powerBound) hu0.le hMLeT (by linarith) hExpLEtaPos.le hExpLEtaLeT
    (mul_nonneg (Nat.cast_nonneg k) hLogQNonneg) hKLogQLeT hEllNonneg (hEllPowLeM.trans hMLeT)).trans (hTPowMono (c' + powerBound + c + 5) globalExponent (by omega))
  have hBetaEstimate := c_mul_term_le_beta_T (β := T ^ powerBound) (by linarith) hu0 (hTPowPos powerBound).le hExpLEtaPos.le hExpLEtaLeTwoMPow
    (hMPowLeT (a + c + 2) (by omega))
  have hExpLEtaMulMSqSqLeT : (Real.exp (L * η) * (m : ℝ) ^ 2) ^ 2 ≤ T :=
    (sq_E_mul_sq_le_pow (by linarith) hExpLEtaPos.le hExpLEtaLeTwoMPow).trans (le_of_eq (by rw [hT, hScaleExponentDef]))
  have hEightCMLeT : 8 * (c : ℝ) * m ≤ T := by
    have := mul_le_mul_of_nonneg_right hEightCLeM hu0.le
    linarith
  have hScaledExpProductLe : 4 * ((m : ℝ) ^ 2 * (T ^ powerBound * Real.exp (L * η) * (m : ℝ) ^ c)) ≤
      T ^ powerBound * Real.exp (K * η) := by
    calc 4 * ((m : ℝ) ^ 2 * (T ^ powerBound * Real.exp (L * η) * (m : ℝ) ^ c)) =
          T ^ powerBound * (4 * (m : ℝ) ^ (c + 2) * Real.exp (L * η)) := by ring
      _ ≤ T ^ powerBound * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (hTPowPos powerBound).le
  have hTwoMLogTwoLoLeT : ((2 * m : ℕ) : ℝ) * Real.log (2 * (lo : ℝ)) ≤ T := by
    push_cast
    have h1 := mul_le_mul_of_nonneg_left (hLogTwoLoLeEll.trans hEllLeM) (by linarith : (0 : ℝ) ≤ 2 * m)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ m) (by positivity : (0 : ℝ) ≤ m * m)
    have h3 : (m : ℝ) * m * m = (m : ℝ) ^ 3 := by ring
    linarith
  have hTLeTPow2 : T ≤ T ^ globalExponent := hTLeTPow globalExponent (by omega)
  have hInvTPowALeOneDivT : (T ^ A)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ hTPos2 (hTLeTPow A hA1)
  have hInvTPowLeFourthPow : (T ^ powerBound)⁻¹ ≤ ((T ^ A)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (hTPowPos _) (hTPowMono _ _ (by omega))
  have hRatioPowLeLambda : (T ^ globalExponent / (T ^ A)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact hTPowLeLambda
  obtain ⟨sc, hScaleData, hScaleC, hTLarge, hELeInvPow, hScaleTau, hScaleAux2, hScaleLo, hScaleY⟩ := exists_scaling_of_params ω hOmegaCondition (by omega)
    hTwoMLogTwoLoLeT (by linarith) hTLeTPow2 (inv_pos.2 (hTPowPos A)) hInvTPowALeOneDivT (inv_pos.2 (hTPowPos powerBound)) hInvTPowLeFourthPow hRatioPowLeLambda
  obtain ⟨sc₁, hScaleOneData, hScaleOneC, hOneLeTPow, hScaleOneError, hScaleOneTau, hScaleOneAux, hScaleOneLo, hScaleOneY⟩ := exists_scaling_of_params ω hOmegaCondition le_rfl
    (by rw [Nat.cast_one, one_mul]; linarith) (by linarith) hTLeTPow2 (inv_pos.2 (hTPowPos A)) hInvTPowALeOneDivT
    (inv_pos.2 (hTPowPos powerBound)) hInvTPowLeFourthPow hRatioPowLeLambda
  obtain ⟨g, hGridBetaEq, hGridEtaEq, hGridKEq⟩ : ∃ g : ExtendedGridPoint, g.β = T ^ powerBound ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ powerBound, η, K, hTPowPos powerBound, hEta, hEtaBound⟩, rfl, rfl, rfl⟩
  have hWideScaleFor : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ powerBound → (T ^ powerBound * T₀) ^ j ≤ T ^ W →
      (T ^ Z)⁻¹ ≤ (T₀ ^ j)⁻¹ → GridSizeBounds j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    unfold GridSizeBounds
    rw [hGridKEq, hGridEtaEq, hGridBetaEq, hScaleLo, hScaleData, hScaleY, Nat.floor_natCast]
    exact ⟨hKLeT.trans h1, hExpKEtaLeT.trans h1, h2, h3.trans hTPowWLeLo, h3.trans hTPowWLeLambda, rfl, hThin.mono47 h4, le_rfl⟩
  have hScaleForJ : ∀ j : ℕ, j ≤ A → (T ^ powerBound * T) ^ j ≤ T ^ W → ScalingGridBounds j sc g := fun j hj h3 => by
    unfold ScalingGridBounds
    rw [hELeInvPow, hGridBetaEq, hScaleTau, hTLarge]
    refine ⟨⟨inv_anti₀ (hTPowPos j) (hTPowMono _ _ hj), le_rfl⟩, hWideScaleFor j T le_rfl (hTPowMono _ _ (by omega)) h3 ?_⟩
    exact inv_anti₀ (hTPowPos j) (hTPowMono _ _ (by omega))
  have hTLeTPowA : T ≤ T ^ A := hTLeTPow A hA1
  have hIteratedPowLe : (T ^ A) ^ cH ≤ T ^ powerBound := by rw [← pow_mul]; exact hTPowMono _ _ (by omega)
  have hWideScaleCH : GridSizeBounds cH sc g (T ^ A) :=
    hWideScaleFor cH (T ^ A) hTLeTPowA hIteratedPowLe hProductPowCHLeTPowW
      (inv_anti₀ (pow_pos (hTPowPos A) cH) (by rw [← pow_mul]; exact hTPowMono _ _ (by omega)))
  have hTPowWLeIteratedPow : T ^ W ≤ (T ^ W) ^ (2 * m + 1) := le_self_pow₀ hOneLeTPowW (by omega)
  have hPowNonneg : ∀ j : ℕ, 0 ≤ (T ^ powerBound * T) ^ j := fun j => (pow_pos (mul_pos (hTPowPos powerBound) hTPos2) j).le
  have hProductPowCHNonneg : 0 ≤ (T ^ powerBound * T ^ A) ^ cH := (pow_pos (mul_pos (hTPowPos powerBound) (hTPowPos A)) cH).le
  refine ⟨{
      sc := sc, sc₁ := sc₁, g := g, L := L, q₀ := ⟨q, hqp⟩, ℓ := ℓ,
      b := b,
      totalExponent := totalExponent,
      k := k,
      T' := T ^ A,
      n_eq := hScaleC, n₁ := hScaleOneC, ω₁ := hScaleOneData.trans hScaleData.symm, T₁ := hOneLeTPow.trans hTLarge.symm,
      e₁ := hScaleOneError.trans hELeInvPow.symm, τ₁ := hScaleOneTau.trans hScaleTau.symm, G₁ := hScaleOneAux.trans hScaleAux2.symm,
      lo₁ := hScaleOneLo.trans hScaleLo.symm, Y₁ := hScaleOneY.trans hScaleY.symm, hCPrimeLeM := hCPrimeLeM2, hTwoLeEll := hTwoLeEll2,
      bound_spec := by rw [hScaleY, hScaleLo]; linarith,
      hScaleValid := hScaleForJ c' (by omega) hP1,
      hLogYLeEll := by rw [hScaleY]; exact hLogTwoLoLeEll,
      hEllLeM3 := hEllLeM, hEllPowLeM2 := hEllPowLeM,
      etaLe2 := by rw [hGridEtaEq]; exact hLCondition,
      hParameterBound7 := by rw [hGridEtaEq]; exact hVrBound,
      hBetaEtaBound := by rw [hGridBetaEq, hGridEtaEq, hGridKEq]; exact hScaledExpProductLe,
      hTPowBound5 := by rw [hTLarge]; exact hMPowLeT c' (by omega),
      hProductLeModulus := by rw [hScaleY, hGridBetaEq, hTLarge]; exact hLargePowerEstimate _ (hPowNonneg c') (hP1.trans hTPowWLeIteratedPow),
      hLogModulusLeMEllSq := hKLogQLeMEllSq,
      hFamilyLowerBounds := fun n _ => by
        rw [hScaleY, hGridBetaEq, hTLarge]
        exact ⟨(hTwoLoMulLeQPowM _ (hPowNonneg c') hP1).trans (hQPowMono _ _ (by omega)), hExpEllPowLeQPowCeil.trans (hQPowMono _ _ (by omega))⟩,
      hGrowthScaleValid := hScaleForJ growthExponent3 (by omega) hP2,
      hLogQBound5 := by rw [hTLarge]; exact hQLeT,
      K_le_two_L := by rw [hGridKEq]; exact hKL,
      hExpLEtaBound := by rw [hGridEtaEq, hTLarge]; exact hVAux,
      hBetaTPowLeQPowB := by rw [hGridBetaEq, hTLarge]; exact hProductPowLeQPowB,
      hYBetaTPowLeQPowAux := by rw [hScaleY, hGridBetaEq, hTLarge]; exact (hTwoLoMulLeQPowM _ (hPowNonneg growthExponent3) hP2).trans (hQPowMono _ _ (by omega)),
      hExponentSumLeK := by omega,
      hKLogQLeT2 := by rw [hTLarge]; exact hKLogQLeT,
      hProductLeQPowK := by
        rw [hScaleY, hGridBetaEq, hTLarge, pow_mul (T ^ powerBound * T) growthExponent3]
        exact hLargePowerEstimate _ (pow_nonneg (hPowNonneg growthExponent3) _) (pow_le_pow_left₀ (hPowNonneg growthExponent3) hP2 _),
      hMPowLeBeta := by
        rw [hGridBetaEq]; exact (pow_le_pow_left₀ hu0.le hMLeT _).trans (hTPowMono _ _ (by omega)),
      hDepthExpressionBound := by rw [hGridBetaEq, hGridEtaEq, hScaleAux2]; exact hPowerBoundEstimate,
      depth_le := by rw [hGridBetaEq, hGridEtaEq, hTLarge]; exact hBetaEstimate,
      hTBound6 := by rw [hTLarge]; exact hTLeTPowA,
      hInvTPrimeLeE := by rw [hELeInvPow],
      hValidScale7 := hWideScaleCH,
      hBetaTPrimePowLeG := by rw [hGridBetaEq, hScaleAux2]; exact hProductPowCHLeTPowW.trans hTPowWLeTPowGlobal,
      hTauUpper3 := by rw [hScaleTau]; exact inv_anti₀ (pow_pos (hTPowPos A) cH) hIteratedPowLe,
      hInvBetaLeTau2 := by rw [hGridBetaEq, hScaleTau],
      hProductLeModulus2 := by rw [hScaleY, hGridBetaEq]; exact hLargePowerEstimate _ hProductPowCHNonneg (hProductPowCHLeTPowW.trans hTPowWLeIteratedPow),
      hModulusLower := by rw [hScaleY, hGridBetaEq]; exact (hTwoLoMulLeQPowM _ hProductPowCHNonneg hProductPowCHLeTPowW).trans (hQPowMono _ _ (by omega)),
      hExpMSqPowLeT := by rw [hGridEtaEq, hTLarge]; exact hExpLEtaMulMSqSqLeT,
      hLogQLeLEtaAdd := by rw [hGridEtaEq]; exact hLogQBound,
      hEtaLeInvM := by rw [hGridEtaEq]; exact hKCondition,
      hExponentLogQLeEllPow := hnb,
      hLogTLeEll := by rw [hTLarge]; exact hLogTLeEll2,
      hTwoLeExpLEta := by rw [hGridEtaEq]; exact hTwoLeVr,
      hEightCMLeT2 := by rw [hTLarge]; exact hEightCMLeT }, hℓ.le⟩

end ZeroEstimates
