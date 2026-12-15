/- Reading edition
Combines a polynomial evaluation estimate with a bound on distinct prime factors to
control the number of squarefree divisors of a nonzero polynomial value.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateDefinitions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial

namespace PolynomialValueDivisorBound

theorem natAbs_eval_le_succ_natDegree_mul_pow (f : ℤ[X]) {H m X : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (hm : 1 ≤ m) (hmLeX : m ≤ X) :
    (f.eval ((m : ℕ) : ℤ)).natAbs ≤ (f.natDegree + 1) * H * X ^ f.natDegree := by
  rw [eval_eq_sum_range]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i * (m : ℤ) ^ i).natAbs
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), H * X ^ f.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have hc : (f.coeff i).natAbs ≤ H := by
            have h := hH i
            rw [← Int.natCast_natAbs] at h
            exact_mod_cast h
          exact Nat.mul_le_mul hc ((Nat.pow_le_pow_left hmLeX i).trans
            (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
    _ = (f.natDegree + 1) * H * X ^ f.natDegree := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]

theorem mul_rpow_le_mul_rpow {A Y t : ℝ} (hA : 1 ≤ A) (hY : 0 ≤ Y) (hOneLeT4 : t ≤ 1) :
    (A * Y) ^ t ≤ A * Y ^ t := by
  rw [Real.mul_rpow (by linarith) hY]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hY _)
  calc A ^ t ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA hOneLeT4
    _ = A := Real.rpow_one A

end PolynomialValueDivisorBound

open PolynomialValueDivisorBound in
theorem value_divisor_bound_of_omega_bound (hO : OmegaPowerBound) : PolynomialValueDivisorBound := by
  intro f H N hr hN hH m X hm hmLeX h0
  set r := f.natDegree with hrDef
  set n := (f.eval ((m : ℕ) : ℤ)).natAbs with hnDef
  have hn : 1 ≤ n := Int.natAbs_pos.mpr h0
  have hM : 1 ≤ 4 * r * N := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 4) hr) hN
    omega
  have hOApplied := hO 2 (4 * r * N) n hM hn
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN
  have hCastEq : (((4 * r * N : ℕ) : ℝ)) = 4 * r * N := by push_cast; ring
  have hInvNonneg : (0 : ℝ) ≤ 1 / ((4 * r * N : ℕ) : ℝ) := by positivity
  have hOneLeT4 : 1 / ((4 * r * N : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hM
  have hle : (n : ℝ) ≤ ((r + 1 : ℝ) * (H + 1)) * (X : ℝ) ^ r := by
    have h := natAbs_eval_le_succ_natDegree_mul_pow f hH hm hmLeX
    have h' : (n : ℝ) ≤ ((r + 1 : ℝ) * H) * (X : ℝ) ^ r := by exact_mod_cast h
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hA : (1 : ℝ) ≤ (r + 1 : ℝ) * (H + 1) := by
    have h1 : (1 : ℝ) ≤ r + 1 := by linarith
    have h2 : (1 : ℝ) ≤ H + 1 := by have := (Nat.cast_nonneg H : (0 : ℝ) ≤ H); linarith
    nlinarith
  have hRpowEq : ((X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ)) = (X : ℝ) ^ (1 / (4 * (N : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX, hCastEq]
    congr 1
    field_simp
  have hC : (0 : ℝ) ≤ (iteratedPowerBound 2 (4 * r * N) : ℝ) := Nat.cast_nonneg _
  calc (2 : ℝ) ^ n.primeFactors.card
        ≤ (iteratedPowerBound 2 (4 * r * N) : ℝ) * (n : ℝ) ^ (1 / ((4 * r * N : ℕ) : ℝ)) := by
          simpa using hOApplied
    _ ≤ (iteratedPowerBound 2 (4 * r * N) : ℝ) *
          (((r + 1 : ℝ) * (H + 1)) * (X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle hInvNonneg) hC
    _ ≤ (iteratedPowerBound 2 (4 * r * N) : ℝ) *
          (((r + 1 : ℝ) * (H + 1)) * ((X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_rpow_le_mul_rpow hA (by positivity) hOneLeT4) hC
    _ = (valueDivisorFactor r H N : ℝ) * (X : ℝ) ^ (1 / (4 * (N : ℝ))) := by
          rw [hRpowEq, valueDivisorFactor]
          push_cast
          ring

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
