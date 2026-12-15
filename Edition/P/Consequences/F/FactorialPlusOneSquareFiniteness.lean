/- Reading edition
P.M32910 · Why does n! + 1 = m² have only finitely many solutions?

The hypothesis is the bound m ≤ 2K · 4^(n(1 + ε)) of P.M75221 for one pair ε, K and for all
solutions (n, m). Squaring it gives
  n! < m² ≤ 4K² · bⁿ, where b = (4^(1 + ε))²
(source lines 15–20). The base b does not depend on n, and bⁿ/n! tends to 0. Choose N so that
(4K² + 1) bⁿ < n! for all n ≥ N (lines 25–27 and 34). Then a solution with n ≥ N would satisfy
n! < 4K² bⁿ ≤ (4K² + 1) bⁿ < n!, which is impossible (lines 30–35).

So n < N, and m ≤ m² = n! + 1 ≤ N! + 1 (lines 37–39). Both coordinates are bounded, and the set
of pairs (n, m) is finite. It contains (4, 5), (5, 11) and (7, 71).
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Floor

public section

namespace ArithmeticResults

open Filter Nat

private theorem factorial_lt_of_factorial_add_one_eq_sq {ε K : ℝ} (hK : FactorialPlusOneSquareBoundAt ε K)
    {n m : ℕ} (h : n ! + 1 = m ^ 2) :
    (n ! : ℝ) < 4 * K ^ 2 * (((4 : ℝ) ^ (1 + ε)) ^ 2) ^ n := by
  have hm := hK n m h
  rw [mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num)] at hm
  have hsq : (n ! : ℝ) + 1 = (m : ℝ) ^ 2 := by exact_mod_cast h
  calc (n ! : ℝ) < (m : ℝ) ^ 2 := by linarith
    _ ≤ (2 * K * ((4 : ℝ) ^ (1 + ε)) ^ n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
    _ = 4 * K ^ 2 * (((4 : ℝ) ^ (1 + ε)) ^ 2) ^ n := by ring

theorem factorial_square_finite_of_bound : FactorialSquareFiniteOfBound := by
  rintro ⟨ε, K, hK⟩
  set b : ℝ := ((4 : ℝ) ^ (1 + ε)) ^ 2
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    (FloorSemiring.tendsto_pow_div_factorial_atTop b).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * K ^ 2 + 1)))
  refine ((Set.finite_Iio N).prod (Set.finite_Iic (N ! + 1))).subset ?_
  rintro ⟨n, m⟩ (h : n ! + 1 = m ^ 2)
  have hn : n < N := by
    by_contra! hle
    have hlt := hN n hle
    have hb : 0 ≤ b ^ n := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hlt
    nlinarith [factorial_lt_of_factorial_add_one_eq_sq hK h]
  refine ⟨hn, ?_⟩
  calc m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
    _ = n ! + 1 := h.symm
    _ ≤ N ! + 1 := by gcongr

end ArithmeticResults
