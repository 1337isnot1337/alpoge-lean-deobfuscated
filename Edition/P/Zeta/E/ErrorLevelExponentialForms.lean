/- Reading edition
Gives prime weightings with arbitrarily large level and explicit radius and degree budget
inequalities. It also proves square-root comparison lemmas and rewrites the third and
fifth error levels as exponentials of log T.
-/

module

public import P.Zeta.S.StackedFamilyDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.ErrorLevelExponentialForms

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag

theorem exists_weighting_large_level (M : ℝ) : ∃ ω : PrimeWeights2, M ≤ ω.Λ := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max 7 ⌈Real.exp M⌉₊)
  have h7 : 7 ≤ p := le_trans (le_max_left _ _) hp
  have hProductLeU : Real.exp M ≤ p :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hpos : 0 < Real.log p := Real.log_pos hp1
  classical
  let P : Nat.Primes := ⟨p, hpp⟩
  refine ⟨PrimeWeights2.mk {P} (fun Q => if Q = P then 1 else 0) (Real.log p) hpos ?_ ?_ ?_ ?_ ?_, ?_⟩
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    rw [hQ]
    exact h7
  · intro Q
    split_ifs <;> norm_num
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    simp [hQ]
  · simp
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    rw [hQ, if_pos rfl]
    show (1 : ℝ) ≤ Real.log (p : ℝ) / Real.log (p : ℝ)
    rw [div_self hpos.ne']
  · show M ≤ Real.log (p : ℝ)
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log p := Real.log_le_log (Real.exp_pos M) hProductLeU

theorem radius_degree_budget {a G K r : ℝ} (ha : 10 ^ 5 ≤ a) (hG : a ^ 1000 ≤ G) (hK : 0 ≤ K)
    (hr : 0 ≤ r) (hRLeK2 : r ≤ K) (hKLeA : K ≤ a) :
    a ^ 10 * G + 20 * (K + 1) * a * (1 + Real.log (a / (a ^ 10)⁻¹)) + r + 2 ≤ 2 * a ^ 10 * G ∧
    a ^ 10 * G ^ 2 + (r + 2) * (2 * a ^ 10 * G) ^ 6 * Real.log ((2 * a ^ 10 * G) ^ 9) ≤
      (2 * a ^ 10 * G) ^ 9 / 10 ^ 9 := by
  have hOneLeA : 1 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := lt_of_lt_of_le one_pos hOneLeA
  have hOneLeG : 1 ≤ G := le_trans (one_le_pow₀ hOneLeA) hG
  have hGPos : 0 < G := lt_of_lt_of_le one_pos hOneLeG
  have hPowerLowerBound : 1 ≤ a ^ 10 := one_le_pow₀ hOneLeA
  constructor
  · have hLogRatioLe : Real.log (a / (a ^ 10)⁻¹) ≤ 11 * a := by
      rw [div_inv_eq_mul, ← pow_succ', Real.log_pow]
      have := Real.log_le_sub_one_of_pos ha0
      push_cast
      nlinarith
    have hLogRatioNonneg : 0 ≤ Real.log (a / (a ^ 10)⁻¹) := by
      apply Real.log_nonneg
      rw [div_inv_eq_mul, ← pow_succ']
      exact one_le_pow₀ hOneLeA
    have h1 : 20 * (K + 1) * a * (1 + Real.log (a / (a ^ 10)⁻¹)) ≤ 20 * (2 * a) * a * (12 * a) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ ha0.le
      linarith
    have h7 : 10 ^ 5 ≤ a ^ 7 := le_trans ha (le_self_pow₀ hOneLeA (by norm_num))
    have h3 : 1 ≤ a ^ 3 := one_le_pow₀ hOneLeA
    have hATenthSplit : a ^ 10 = a ^ 7 * a ^ 3 := by ring
    have h4 : 482 * a ^ 3 ≤ a ^ 10 := by rw [hATenthSplit]; nlinarith
    have h5 : a ≤ a ^ 3 := le_self_pow₀ hOneLeA (by norm_num)
    have hCubicSumLeATenth : 480 * a ^ 3 + a + 2 ≤ a ^ 10 := by nlinarith
    have hATenthLeMulG : a ^ 10 ≤ a ^ 10 * G := le_mul_of_one_le_right (by positivity) hOneLeG
    nlinarith
  · set S₁ := 2 * a ^ 10 * G with hS₁
    have hS1 : 10 ^ 10 ≤ S₁ := by
      have : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
        calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
          _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) ha 10
      have : a ^ 10 ≤ S₁ := by rw [hS₁]; nlinarith
      linarith [show (10 : ℝ) ^ 10 ≤ 10 ^ 50 by norm_num]
    have hS0 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS1
    have hOneLeSOne : 1 ≤ S₁ := le_trans (by norm_num) hS1
    have hD : a ^ 10 * G ^ 2 ≤ S₁ ^ 2 := by
      rw [hS₁]
      have : a ^ 10 ≤ a ^ 20 := pow_le_pow_right₀ hOneLeA (by norm_num)
      nlinarith [sq_nonneg G, mul_pos hGPos hGPos]
    have hRAddTwoLeSOne : r + 2 ≤ S₁ := by
      have : a + 2 ≤ 3 * a := by linarith
      have : 3 * a ≤ S₁ := by
        rw [hS₁]
        have hTenPowNineLe : 2 ≤ a ^ 9 := le_trans (by norm_num) (le_trans ha (le_self_pow₀ hOneLeA (by norm_num)))
        have hPowerStep : a ^ 10 = a * a ^ 9 := by ring
        have hTwoALeATenth : 2 * a ≤ a ^ 10 := by rw [hPowerStep]; nlinarith
        have : a ^ 10 ≤ a ^ 10 * G := le_mul_of_one_le_right (by positivity) hOneLeG
        nlinarith
      linarith
    have hlg : Real.log (S₁ ^ 9) ≤ 9 * S₁ := by
      rw [Real.log_pow]
      have := Real.log_le_sub_one_of_pos hS0
      push_cast
      linarith
    have hLogSNinthNonneg : 0 ≤ Real.log (S₁ ^ 9) := Real.log_nonneg (one_le_pow₀ hOneLeSOne)
    have hmid : (r + 2) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ S₁ * S₁ ^ 6 * (9 * S₁) := by
      apply mul_le_mul _ hlg hLogSNinthNonneg (by positivity)
      exact mul_le_mul_of_nonneg_right hRAddTwoLeSOne (by positivity)
    have hsq : S₁ ^ 2 ≤ S₁ ^ 8 := pow_le_pow_right₀ hOneLeSOne (by norm_num)
    have hTenPowNineLe : S₁ ^ 9 = S₁ * S₁ ^ 8 := by ring
    have hfin : 10 * S₁ ^ 8 ≤ S₁ ^ 9 / 10 ^ 9 := by
      rw [hTenPowNineLe, le_div_iff₀ (by norm_num)]
      have : 0 ≤ S₁ ^ 8 := by positivity
      nlinarith
    have : S₁ * S₁ ^ 6 * (9 * S₁) = 9 * S₁ ^ 8 := by ring
    linarith

theorem le_of_sq_le_half_sq {d e m ε : ℝ} (hPowDvdPow : 0 ≤ d) (he0 : 0 ≤ e) (hm0 : 0 ≤ m) (hε0 : 0 ≤ ε)
    (hd : d ≤ Real.sqrt 2 * m + 4 * ε) (he : e ^ 2 ≤ d ^ 2 / 2) : e ≤ m + 3 * ε := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hs1 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  have hsq : d ^ 2 ≤ (Real.sqrt 2 * m + 4 * ε) ^ 2 := pow_le_pow_left₀ hPowDvdPow hd 2
  have hx2 : (Real.sqrt 2 * m + 4 * ε) ^ 2 = 2 * m ^ 2 + 8 * Real.sqrt 2 * (m * ε) + 16 * ε ^ 2 := by
    rw [add_sq, mul_pow, hs]
    ring
  have hk : Real.sqrt 2 * (m * ε) ≤ 3 / 2 * (m * ε) := mul_le_mul_of_nonneg_right hs1 (mul_nonneg hm0 hε0)
  have hESqLe : e ^ 2 ≤ (m + 3 * ε) ^ 2 := by nlinarith
  nlinarith

theorem error_product_le_sq {L ε m s e₅ : ℝ} (hLogLarge2 : 5000 ≤ L) (hEpsEq6 : ε = Real.exp (L * (-(1 / 27))))
    (hLowDigit2 : e₅ = Real.exp (L * (-(1 / 243)))) (hm0 : 0 ≤ m) (hs0 : 0 ≤ s)
    (hm : m ≤ Real.exp (L * (1 / 200))) (hs : s ≤ Real.exp (L * (1 / 200))) :
    20 * ε * (m + s + 1) ≤ e₅ ^ 2 := by
  have hB1 : 1 ≤ Real.exp (L * (1 / 200)) := Real.one_le_exp (by linarith)
  have hε0 : 0 ≤ ε := by rw [hEpsEq6]; exact (Real.exp_pos _).le
  have h1 : 20 * ε * (m + s + 1) ≤ 60 * (ε * Real.exp (L * (1 / 200))) := by nlinarith
  have h2 : ε * Real.exp (L * (1 / 200)) = Real.exp (L * (-(1 / 27)) + L * (1 / 200)) := by
    rw [hEpsEq6, ← Real.exp_add]
  have h3 : e₅ ^ 2 = Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := by
    rw [hLowDigit2, sq, Real.exp_add]
  have hSixtyLeExp : (60 : ℝ) ≤ Real.exp 59 := by linarith [Real.add_one_le_exp (59 : ℝ)]
  have h4 : 60 * Real.exp (L * (-(1 / 27)) + L * (1 / 200)) ≤
      Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := by
    calc 60 * Real.exp (L * (-(1 / 27)) + L * (1 / 200))
        ≤ Real.exp 59 * Real.exp (L * (-(1 / 27)) + L * (1 / 200)) :=
          mul_le_mul_of_nonneg_right hSixtyLeExp (Real.exp_pos _).le
      _ = Real.exp (59 + (L * (-(1 / 27)) + L * (1 / 200))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := Real.exp_le_exp.2 (by linarith)
  rw [h3]
  rw [h2] at h1
  linarith

theorem le_of_sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

theorem error_levels_exp_form {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) :
    5000 ≤ Real.log sc.T ∧ PrimePowerApproximation.lowDigitSum sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) ∧
      PrimePowerApproximation.lowDigitSum sc 5 = Real.exp (Real.log sc.T * (-(1 / 243))) ∧
      sc.T ^ (1 / 200 : ℝ) = Real.exp (Real.log sc.T * (1 / 200)) ∧ PrimePowerApproximation.lowDigitSum sc 3 ≤ 1 / 2 := by
  have hTPowLower : (10 : ℝ) ^ 5000 ≤ sc.T := hScaled8.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTPowLower
  have hProductLeU : ∀ x : ℝ, sc.T ^ x = Real.exp (Real.log sc.T * x) := fun x => Real.rpow_def_of_pos hTPos x
  have hLogLarge2 : 5000 ≤ Real.log sc.T := by
    have hPowerLowerBound : (1 : ℝ) ≤ Real.log 10 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h := Real.log_le_log (by positivity) hTPowLower
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hEpsEq6 : PrimePowerApproximation.lowDigitSum sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 3)) = _
    rw [hProductLeU]
    norm_num
  have hLowDigit2 : PrimePowerApproximation.lowDigitSum sc 5 = Real.exp (Real.log sc.T * (-(1 / 243))) := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    rw [hProductLeU]
    norm_num
  refine ⟨hLogLarge2, hEpsEq6, hLowDigit2, hProductLeU _, ?_⟩
  rw [hEpsEq6]
  have h1 : Real.exp (Real.log sc.T * (-(1 / 27))) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  linarith [Real.exp_neg_one_lt_d9]

end ZetaTheory.GradedFlag.ErrorLevelExponentialForms
