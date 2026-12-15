/- Reading edition
Constructs natural moduli Q0 and a larger modulus satisfying explicit polynomial lower
bounds in T and a logarithmic upper bound U, first in raw real form and then from regime
hypotheses.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ModulusBounds3

open ZeroEstimates AuxiliaryTheory ZetaTheory.TransferCertificate

private theorem exists_moduli_real {T S Θ h τ Y z U M q : ℝ} {n r' : ℕ}
    (hT : 100 ≤ T) (hS : 10 ≤ S) (hST : S ^ 2 ≤ T) (hr' : (r' : ℝ) ≤ S) (hThetaNonneg8 : 0 ≤ Θ) (hΘ : Θ ≤ S)
    (hLogHLeS : Real.log h ≤ S) (hh : 1 ≤ h) (hU : z + 20 * Real.log T + S ^ 2 ≤ U) (hz : 1 ≤ z)
    (hQNonneg2 : 0 ≤ q) (hq : Real.log q ≤ z) (hM1 : 1 ≤ M)
    (hM : Real.log M ≤ U - 20 * Real.log T - 2 * r') (hτ : h⁻¹ ≤ τ) (hY : n * Real.log Y ≤ Θ)
    (hn : 1 ≤ n) :
    ∃ Q₀ ceilQ : ℕ, 0 < Q₀ ∧ 0 < ceilQ ∧ M * T ^ 4 ≤ Q₀ ∧ 10 * Y ^ n * T ≤ τ * Q₀ ∧
      4 ^ r' * (r' + 1) * T ^ 10 * (Q₀ : ℝ) ≤ ceilQ ∧ q * T ^ 10 ≤ ceilQ ∧ Real.log ceilQ ≤ U := by
  obtain ⟨L, rfl⟩ : ∃ L, T = Real.exp L := ⟨Real.log T, (Real.exp_log (by linarith)).symm⟩
  obtain ⟨H, rfl⟩ : ∃ H, h = Real.exp H := ⟨Real.log h, (Real.exp_log (by linarith)).symm⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = Real.exp m := ⟨Real.log M, (Real.exp_log (by linarith)).symm⟩
  simp only [Real.log_exp] at hU hM hLogHLeS
  have hL : 0 ≤ L := by
    by_contra hneg
    have := Real.exp_lt_exp.mpr (lt_of_not_ge hneg)
    rw [Real.exp_zero] at this
    linarith
  have hElevenLeExpL : (11 : ℝ) ≤ Real.exp L := by linarith
  have hFourLeExpL : (4 : ℝ) ≤ Real.exp L := by linarith
  have hFourSLeSSq : 4 * S ≤ S ^ 2 := by nlinarith
  have h4 : (4 : ℝ) ^ r' ≤ Real.exp (2 * r') := by
    have e2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith
    calc (4 : ℝ) ^ r' ≤ Real.exp 2 ^ r' := pow_le_pow_left₀ (by norm_num) e2 r'
      _ = Real.exp (2 * r') := by rw [← Real.exp_nat_mul, mul_comm]
  have hr1 : (r' : ℝ) + 1 ≤ Real.exp L := by nlinarith
  have hYPowLeExpTheta : Y ^ n ≤ Real.exp Θ := by
    rcases eq_or_ne Y 0 with h0 | h0
    · rw [h0, zero_pow (by omega)]; exact (Real.exp_pos _).le
    · calc Y ^ n ≤ |Y| ^ n := by rw [← abs_pow]; exact le_abs_self _
        _ = Real.exp (n * Real.log Y) := by
          rw [Real.exp_nat_mul, ← Real.log_abs, Real.exp_log (abs_pos.mpr h0)]
        _ ≤ Real.exp Θ := Real.exp_le_exp.mpr hY
  have hqz : q ≤ Real.exp z := by
    rcases eq_or_lt_of_le hQNonneg2 with h0 | h0
    · rw [← h0]; exact (Real.exp_pos _).le
    · calc q = Real.exp (Real.log q) := (Real.exp_log h0).symm
        _ ≤ Real.exp z := Real.exp_le_exp.mpr hq
  have hExpSumNonneg : (0 : ℝ) ≤ Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H := by positivity
  have hExpSumUpper : Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H ≤
      (⌈Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H⌉₊ : ℝ) := Nat.le_ceil _
  have hCeilExpLt : (⌈Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H⌉₊ : ℝ) <
      Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H + 1 := Nat.ceil_lt_add_one hExpSumNonneg
  have hExpMTermPos : 0 < Real.exp m * Real.exp L ^ 4 := by positivity
  have hExpThetaTermPos : 0 < 10 * Real.exp Θ * Real.exp L * Real.exp H := by positivity
  set Q₀ : ℕ := ⌈Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H⌉₊ with hQ3
  have hQZeroPos : (0 : ℝ) < Q₀ := by linarith
  have hA : (0 : ℝ) < 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 := by positivity
  have hScaledQZeroLe : 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ ≤ 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 *
      (Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H + 1) :=
    mul_le_mul_of_nonneg_left hCeilExpLt.le hA.le
  have hQExpPowNonneg : 0 ≤ q * Real.exp L ^ 10 := by positivity
  have hScaledExpMLeExpU : 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * (Real.exp m * Real.exp L ^ 4)) ≤ Real.exp U := by
    calc 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * (Real.exp m * Real.exp L ^ 4))
        ≤ Real.exp L * (Real.exp (2 * r') * Real.exp L * Real.exp L ^ 10 *
          (Real.exp (U - 20 * L - 2 * r') * Real.exp L ^ 4)) := by gcongr
      _ = Real.exp (U - 4 * L) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp U := Real.exp_le_exp.mpr (by linarith)
  have hb : 10 * Real.exp Θ * Real.exp L * Real.exp H + 1 ≤
      Real.exp L * (Real.exp Θ * Real.exp L * Real.exp H) := by
    have hp : 1 ≤ Real.exp Θ * Real.exp L * Real.exp H := by
      rw [← Real.exp_add, ← Real.exp_add]
      have hH : 0 ≤ H := by
        by_contra hneg
        have := Real.exp_lt_exp.mpr (lt_of_not_ge hneg)
        rw [Real.exp_zero] at this
        linarith
      exact Real.one_le_exp (by linarith)
    have := mul_le_mul_of_nonneg_right hElevenLeExpL (le_trans zero_le_one hp)
    linarith
  have hScaledExpThetaBound : 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 *
      (10 * Real.exp Θ * Real.exp L * Real.exp H + 1)) ≤ Real.exp U := by
    calc 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * (10 * Real.exp Θ * Real.exp L * Real.exp H + 1))
        ≤ Real.exp L * (Real.exp (2 * r') * Real.exp L * Real.exp L ^ 10 *
          (Real.exp L * (Real.exp Θ * Real.exp L * Real.exp H))) := by gcongr
      _ = Real.exp (2 * r' + Θ + H + 14 * L) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp U := Real.exp_le_exp.mpr (by linarith)
  have hFourQExpPowLeExpU : 4 * (q * Real.exp L ^ 10) ≤ Real.exp U := by
    calc 4 * (q * Real.exp L ^ 10) ≤ Real.exp L * (Real.exp z * Real.exp L ^ 10) := by gcongr
      _ = Real.exp (z + 11 * L) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp U := Real.exp_le_exp.mpr (by nlinarith)
  have hFourLeExpU : (4 : ℝ) ≤ Real.exp U := le_trans hFourLeExpL (Real.exp_le_exp.mpr (by nlinarith))
  have hScaledSumNonneg : (0 : ℝ) ≤ 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ + q * Real.exp L ^ 10 := by positivity
  have hLeCeilQ := Nat.le_ceil (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ + q * Real.exp L ^ 10)
  have hCeilQLt := Nat.ceil_lt_add_one hScaledSumNonneg
  set ceilQ : ℕ := ⌈4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ + q * Real.exp L ^ 10⌉₊ with hQLeAux
  have hScaledQZeroPos : 0 < 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ := mul_pos hA hQZeroPos
  have hCeilQPos : (0 : ℝ) < ceilQ := by linarith
  refine ⟨Q₀, ceilQ, by exact_mod_cast hQZeroPos, by exact_mod_cast hCeilQPos, by linarith, ?_, by linarith,
    by linarith, ?_⟩
  · calc 10 * Y ^ n * Real.exp L ≤ 10 * Real.exp Θ * Real.exp L := by gcongr
      _ = (Real.exp H)⁻¹ * (10 * Real.exp Θ * Real.exp L * Real.exp H) := by
        rw [inv_mul_eq_div, eq_div_iff (Real.exp_pos H).ne']
      _ ≤ τ * Q₀ := mul_le_mul hτ (by linarith) hExpThetaTermPos.le (le_trans (by positivity) hτ)
  · rw [Real.log_le_iff_le_exp hCeilQPos]
    linarith

theorem exists_moduli_with_growth_bounds {c : ℕ} (hc : 4000 ≤ c) {Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ}
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {z lo U radius3 US zc δ δ₁ o e Λ : ℝ}
    (hN : ParameterSet h η β r k₀) (hR : ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc δ δ₁ o e Λ)
    {q M : ℕ} (hq : Real.log q ≤ z) (hz : 1 ≤ z) (hM1 : 1 ≤ M)
    (hM : Real.log M ≤ U - 20 * Real.log sc.T - 2 * segmentDegree β r) :
    ∃ Q₀ ceilQ : ℕ, 0 < Q₀ ∧ 0 < ceilQ ∧ (M : ℝ) * sc.T ^ 4 ≤ Q₀ ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ ∧
      4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * (Q₀ : ℝ) ≤ ceilQ ∧ (q : ℝ) * sc.T ^ 10 ≤ ceilQ ∧
      Real.log ceilQ ≤ U := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTenLeTRoot : (10 : ℝ) ≤ sc.T ^ (1 / 4000 : ℝ) := by
    have h1 : (10 : ℝ) ^ (4000 : ℕ) ≤ sc.T :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hR.env.prime_power_scale_of_bounds.1
    have h2 : ((10 : ℝ) ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) = 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (10 : ℝ) = ((10 : ℝ) ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) := h2.symm
      _ ≤ sc.T ^ (1 / 4000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hS2 : sc.T ^ (1 / 2000 : ℝ) = (sc.T ^ (1 / 4000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hST : (sc.T ^ (1 / 4000 : ℝ)) ^ 2 ≤ sc.T := by
    rw [← hS2]
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hThetaNonneg8 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.hSizeLeTheta
  have hThetaLeTRoot : Θ ≤ sc.T ^ (1 / 4000 : ℝ) := by
    rcases le_or_gt Θ 1 with h1 | h1
    · linarith
    · have h2 : Θ ^ (4000 : ℕ) ≤ sc.T := le_trans (pow_le_pow_right₀ h1.le hc) hR.env.powerBound2
      have h3 : (Θ ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) = Θ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaNonneg8]; norm_num
      calc Θ = (Θ ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) := h3.symm
        _ ≤ sc.T ^ (1 / 4000 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have hh : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) hR.env.threshold_le_half
  have hU : z + 20 * Real.log sc.T + (sc.T ^ (1 / 4000 : ℝ)) ^ 2 ≤ U := by
    rw [← hS2]; exact hR.hULower8
  exact exists_moduli_real sc.hundred_le_T hTenLeTRoot hST (le_trans hR.hSizeLeTheta hThetaLeTRoot) hThetaNonneg8 hThetaLeTRoot hR.log_h_le_log_mul hh hU hz
    (Nat.cast_nonneg _) hq (by exact_mod_cast hM1) hM hR.env.hLowScale hR.env.secondUpperBound sc.one_le_n

end ZetaTheory.SieveParams.ModulusBounds3
