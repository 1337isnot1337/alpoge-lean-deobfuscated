/- Reading edition
Shows prime sums over Iic n and Ioc 0 n agree, bounds replacing x by a nearby perfect
square in kernel-integral prime sums, and assembles component estimates into the main
bound.
-/

module
public import P.AuxiliaryBounds.B.BandApproximantHypotheses
public import P.AuxiliaryBounds.P.PrimeSumKernelIntegralBound
public import P.ZeroEstimates.C.ChebyshevPrimeLogSumBounds
public import P.ZeroEstimates.Q.QuarticKernelIntegralBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

namespace ZeroEstimates

open Real Filter

theorem sum_primes_Iic_eq_Ioc (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Iic n with p.Prime, f p = ∑ p ∈ Finset.Ioc 0 n with p.Prime, f p := by
  congr 1

theorem prime_sum_le_square_replacement {x x' Z : ℝ} {m : ℕ} (hx : 1 ≤ x) (hSqrtLeM2 : √x ≤ m) (hms : (m : ℝ) < √x + 1)
    (hDataZ : 1 ≤ Z) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (quarticKernelIntegral ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
          quarticKernelIntegral (x' / p) / x') + 24 * (2 * log Z + 2) / √x := by
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have hxx : √x * √x = x := mul_self_sqrt (by linarith)
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 : x * (3 / √x) = 3 * √x := by
    rw [show x * (3 / √x) = 3 * (x / √x) by ring, div_sqrt]
  have hhi : (m : ℝ) ^ 2 ≤ x * (1 + 3 / √x) := by
    rw [mul_add, mul_one, h3]
    nlinarith [mul_lt_mul'' hms hms hm0 hm0]
  have hApproximation9 := sum_prime_log_mul_kappa_diff_le (κ := quarticKernelIntegral)
    (fun y₀ y₁ h₀ h₁ => quartic_average_log_variation_le h₀ h₁) hx0 hlo hhi hDataZ
  rw [sum_primes_Iic_eq_Ioc, sum_primes_Iic_eq_Ioc, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) hApproximation9
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg p)
  rw [abs_sub_comm]
  exact le_trans (le_of_eq (by ring)) (le_abs_self _)

theorem smoothed_prime_bound_of_hypotheses : ComponentsImplyMainBound := by
  unfold ComponentsImplyMainBound boxKernelGapTruncated
  intro hW hH hKeyIneq hC hR δ hδ
  obtain ⟨c, c', hConjugate, cH, hc, C, hAEstimate⟩ := prime_kernel_sum_bound hW hH hKeyIneq hC hR
  obtain ⟨D, m₀, hP⟩ := exists_log_length_bound c c' hConjugate cH hc
  have hb : 0 < 1 / 2 - δ := by linarith
  have hLogPowEventuallyLe := (isLittleO_log_rpow_rpow_atTop ((2 * c + 4 : ℕ) : ℝ) hb).bound one_pos
  refine ⟨(|C| + 96) * |D| ^ (2 * c + 4), ?_⟩
  filter_upwards [hLogPowEventuallyLe, eventually_ge_atTop (max 4 ((m₀ : ℝ) ^ 2))] with x hxl hx
  have hFourLeX : 4 ≤ x := le_trans (le_max_left _ _) hx
  have hBaseSqLeX : (m₀ : ℝ) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := sqrt_nonneg x
  have hTwoLeSqrtX : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hFourLeX
  have hxx : √x * √x = x := mul_self_sqrt hx0.le
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈√x⌉₊ := ⟨_, rfl⟩
  have hSqrtLeM2 : √x ≤ m := hm ▸ Nat.le_ceil _
  have hms : (m : ℝ) < √x + 1 := hm ▸ Nat.ceil_lt_add_one hs0
  have hm0 : (0 : ℝ) < m := by linarith
  have hMLeX : (m : ℝ) ≤ x := by nlinarith
  have hXLeMSq : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have hBaseLeM : m₀ ≤ m := by
    have h : (m₀ : ℝ) ≤ √x := by
      rw [← sqrt_sq (Nat.cast_nonneg m₀)]
      exact sqrt_le_sqrt hBaseSqLeX
    exact_mod_cast h.trans hSqrtLeM2
  obtain ⟨P, hPSpec⟩ := hP m hBaseLeM
  have hTwoLeExp : 2 ≤ Real.exp (P.L * P.g.η) := P.hTwoLeExpLEta
  have hExpPos : 0 < Real.exp (P.L * P.g.η) := exp_pos _
  have hOneLeExpMulMSqSq : 1 ≤ (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  refine ⟨Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2, ?_, (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2, le_rfl, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 hTwoLeExp) (sq_nonneg (m : ℝ))]
  have hApproximation9 := prime_sum_le_square_replacement (x' := Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) (by linarith) hSqrtLeM2 hms hOneLeExpMulMSqSq
  have hat := hAEstimate m P
  have hLEtaLeLogRatio : (P.L : ℝ) * P.g.η ≤ log (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x) := by
    have h : Real.exp (P.L * P.g.η) ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x := by
      rw [le_div_iff₀ hx0]
      exact mul_le_mul_of_nonneg_left hXLeMSq hExpPos.le
    calc (P.L : ℝ) * P.g.η = log (Real.exp (P.L * P.g.η)) := (log_exp _).symm
      _ ≤ _ := log_le_log hExpPos h
  have hTwoLeEll2 : 2 ≤ P.ℓ := P.hTwoLeEll
  have hEllPowNonneg : 0 ≤ P.ℓ ^ (2 * c + 4) := pow_nonneg (by linarith) _
  have hEllLePow : P.ℓ ≤ P.ℓ ^ (2 * c + 4) := le_self_pow₀ (by linarith) (by omega)
  have hlm : 0 ≤ log (m : ℝ) := log_nonneg (by linarith)
  have hEllLeAbsDMulLogX : P.ℓ ≤ |D| * log x :=
    hPSpec.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) hlm).trans
      (mul_le_mul_of_nonneg_left (log_le_log hm0 hMLeX) (abs_nonneg D)))
  have hL : log x ^ (2 * c + 4) ≤ x ^ (1 / 2 - δ) := by
    have hLogXNonneg : 0 ≤ log x := log_nonneg (by linarith)
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg hLogXNonneg _), abs_of_nonneg (rpow_nonneg hx0.le _)] at hxl
    exact hxl
  have hEllPowLe : P.ℓ ^ (2 * c + 4) ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := by
    calc P.ℓ ^ (2 * c + 4) ≤ (|D| * log x) ^ (2 * c + 4) := pow_le_pow_left₀ (by linarith) hEllLeAbsDMulLogX _
      _ = |D| ^ (2 * c + 4) * log x ^ (2 * c + 4) := mul_pow _ _ _
      _ ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := mul_le_mul_of_nonneg_left hL (by positivity)
  have hZT : log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ :=
    (log_le_log (by linarith) P.hExpMSqPowLeT).trans P.hLogTLeEll
  have hSqrtXPos : 0 < √x := by linarith
  have hEllPowDivMLe : C * P.ℓ ^ (2 * c + 4) / m ≤ |C| * P.ℓ ^ (2 * c + 4) / √x :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hEllPowNonneg) hm0.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) hEllPowNonneg) hSqrtXPos hSqrtLeM2)
  have hLogTermDivSqrtLe : 24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      96 * P.ℓ ^ (2 * c + 4) / √x :=
    div_le_div_of_nonneg_right (by linarith) hs0
  have hE : C * P.ℓ ^ (2 * c + 4) / m +
      24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
    calc _ ≤ |C| * P.ℓ ^ (2 * c + 4) / √x + 96 * P.ℓ ^ (2 * c + 4) / √x := add_le_add hEllPowDivMLe hLogTermDivSqrtLe
      _ = (|C| + 96) * P.ℓ ^ (2 * c + 4) / √x := by ring
      _ ≤ (|C| + 96) * (|D| ^ (2 * c + 4) * x ^ (1 / 2 - δ)) / √x := by
        gcongr
      _ = (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
        rw [sqrt_eq_rpow, mul_div_assoc, mul_div_assoc, ← rpow_sub hx0,
          show (1 : ℝ) / 2 - δ - 1 / 2 = -δ by ring]
        ring
  linarith

end ZeroEstimates
