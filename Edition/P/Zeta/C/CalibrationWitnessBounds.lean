/- Reading edition
For Θ⁶⁰⁰⁰ ≤ T, proves basic comparisons of Θ, log T and T^(1/1000), and finds a modulus Q
≥ qT¹⁰ whose logarithm lies in a prescribed window.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.CellLemmas

theorem theta_log_and_rpow_bounds {T Θ : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 6000 ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) ∧ 4 * Θ + 1 + 10 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have hThetaPos : 0 < Θ := by linarith
  have hTPos4 : 0 < T := lt_of_lt_of_le (pow_pos hThetaPos _) hT
  set s := T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hTPos4 _
  have hSPow : s ^ 2000 = T := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num
  have hSSq : s ^ 2 = T ^ (1 / 1000 : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num
  have hThetaCubeLe : Θ ^ 3 ≤ s := by
    have h1 : (Θ ^ 6000) ^ (1 / 2000 : ℝ) ≤ s := Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : (Θ ^ 6000) ^ (1 / 2000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaPos.le]
      norm_num
    rw [h2] at h1
    exact h1
  have hThetaLeCube : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hHundredCubeLe : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have hSLarge : 1000000 ≤ s := by norm_num at hHundredCubeLe; linarith
  have hLogTLe : Real.log T ≤ 2000 * s := by
    rw [← hSPow, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hs0
    push_cast
    linarith
  have hFourSSqLe : 4 * s ^ 2 ≤ T := by
    rw [← hSPow]
    have h4 : s ≤ s ^ 1998 := le_self_pow₀ (by linarith) (by norm_num)
    calc 4 * s ^ 2 ≤ s ^ 1998 * s ^ 2 := by nlinarith [pow_pos hs0 2]
      _ = s ^ 2000 := by ring
  have hss : 1000000 * s ≤ s ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← hSSq]
    nlinarith
  · rw [← hSSq]
    nlinarith
  · rw [← hSSq]
    linarith

theorem exists_large_modulus_with_log_bound {T Θ b : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 6000 ≤ T) (hb : b ≤ 3 * Θ) (q : ℕ) (hqPos2 : 0 < q)
    (hq : Real.log q ≤ Θ) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ b ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ) ∧
      Real.log Q ≤ T / 4 := by
  obtain ⟨_, h2, h3⟩ := theta_log_and_rpow_bounds hΘ hT
  have hThetaPos : 0 < Θ := by linarith
  have hOneLeT : 1 ≤ T := le_trans (one_le_pow₀ (by linarith)) hT
  have hTPos4 : 0 < T := by linarith
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast hqPos2
  have hOneLeTPow : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hOneLeT
  have hOneLeQT : (1 : ℝ) ≤ q * T ^ 10 := by nlinarith
  set L := Real.log ((q : ℝ) * T ^ 10) + max b 0 with hL
  have hLogNonneg : 0 ≤ Real.log ((q : ℝ) * T ^ 10) := Real.log_nonneg hOneLeQT
  have hmax : 0 ≤ max b 0 := le_max_right _ _
  have hLNonneg : 0 ≤ L := by linarith
  have hQTLeExp : (q : ℝ) * T ^ 10 ≤ Real.exp L := by
    rw [hL, Real.exp_add, Real.exp_log (by linarith)]
    have : 1 ≤ Real.exp (max b 0) := Real.one_le_exp hmax
    nlinarith
  have hOneLeExp : 1 ≤ Real.exp L := Real.one_le_exp hLNonneg
  have hQ : Real.exp L ≤ (⌈Real.exp L⌉₊ : ℝ) := Nat.le_ceil _
  have hCeilLt : (⌈Real.exp L⌉₊ : ℝ) < Real.exp L + 1 := Nat.ceil_lt_add_one (Real.exp_pos L).le
  have hCeilPos : (0 : ℝ) < ⌈Real.exp L⌉₊ := lt_of_lt_of_le (Real.exp_pos L) hQ
  have hLLeLogCeil : L ≤ Real.log ⌈Real.exp L⌉₊ := by
    have := Real.log_le_log (Real.exp_pos L) hQ
    rwa [Real.log_exp] at this
  have hLogCeilLe : Real.log ⌈Real.exp L⌉₊ ≤ L + 1 := by
    have h1 : (⌈Real.exp L⌉₊ : ℝ) ≤ 2 * Real.exp L := by linarith
    have h2' := Real.log_le_log hCeilPos h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos L).ne', Real.log_exp] at h2'
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hLU : L ≤ 4 * Θ + 10 * Real.log T := by
    have e : Real.log ((q : ℝ) * T ^ 10) = Real.log q + 10 * Real.log T := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
      push_cast
      ring
    have hMaxLe : max b 0 ≤ 3 * Θ := max_le hb (by linarith)
    rw [hL, e]
    linarith
  refine ⟨⌈Real.exp L⌉₊, by exact_mod_cast hCeilPos, hQTLeExp.trans hQ, ?_, ?_, ?_⟩
  · linarith [le_max_left b 0]
  · linarith
  · linarith

end ZetaTheory.SieveParams.Sieve.CellLemmas
