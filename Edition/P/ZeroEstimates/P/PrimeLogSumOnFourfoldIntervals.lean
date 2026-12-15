/- Reading edition
Uses bounds on the Chebyshev theta function to show that the sum of logarithms of primes
in [x, 4x] is at least x for x ≥ 10⁶.
-/

module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Real

namespace ZeroEstimates.PrimeLogIntervalBounds

theorem self_le_theta_four_mul_sub_theta {x : ℝ} (hx : 10 ^ 6 ≤ x) : x ≤ Chebyshev.theta (4 * x) - Chebyshev.theta x := by
  have hx0 : 0 < x := by linarith
  have hlo := Chebyshev.theta_ge' (x := 4 * x) (by linarith)
  have hhi := Chebyshev.theta_le_log4_mul_x hx0.le
  set v := √(√(√x)) with hWitness
  have hVNonneg : 0 ≤ v := Real.sqrt_nonneg _
  have h2 : √(√x) = v ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have h4 : √x = v ^ 4 := by
    rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, ← h2, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hXEqVEight : x = v ^ 8 := by
    rw [show v ^ 8 = (v ^ 4) ^ 2 by ring, ← h4, Real.sq_sqrt hx0.le]
  have hFiveLeV : 5 ≤ v := by
    by_contra h
    push_neg at h
    have : v ^ 8 < 5 ^ 8 := pow_lt_pow_left₀ h hVNonneg (by norm_num)
    nlinarith
  have hVPos : 0 < v := by linarith
  have hLogXLeEightV : Real.log x ≤ 8 * v := by
    rw [hXEqVEight, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hVPos
    push_cast
    linarith
  have hLogFourLeThree : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hLogFiveLeFour : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have hLogFourX : Real.log (4 * x) ≤ 3 + 8 * v := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith
  have hLogFourXAddTwo : Real.log (4 * x + 2) ≤ 4 + 8 * v := by
    have : Real.log (4 * x + 2) ≤ Real.log (5 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at this
    linarith
  have hsq : √(4 * x) = 2 * v ^ 4 := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), h4]
  have hLogFourEq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hLogFourXNonneg : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  rw [hsq] at hlo
  rw [hLogFourEq] at hhi
  have hScaledLogFourXBound : 2 * (2 * v ^ 4) * Real.log (4 * x) ≤ 4 * v ^ 4 * (3 + 8 * v) := by
    have : 0 ≤ v ^ 4 := by positivity
    nlinarith
  have hCubeLower : 125 ≤ v ^ 3 := by nlinarith
  have hSumLeScaledVEight : 4 + 8 * v + 4 * v ^ 4 * (3 + 8 * v) + 1 ≤ (2 * 0.6931471803 - 1) * v ^ 8 := by
    have hVFourthNonneg : 0 ≤ v ^ 4 := by positivity
    have hVPowFiveNonneg : 0 ≤ v ^ 5 := by positivity
    have e1 : v ^ 8 = v ^ 3 * v ^ 5 := by ring
    have e2 : v ^ 5 = v * v ^ 4 := by ring
    have hFiveVFourthLeVFifth : 5 * v ^ 4 ≤ v ^ 5 := by rw [e2]; nlinarith
    have h1 : 1 ≤ v ^ 4 := by nlinarith
    nlinarith
  have hxv : (2 * 0.6931471803 - 1) * v ^ 8 ≤ (2 * Real.log 2 - 1) * x := by
    rw [hXEqVEight]
    have : 0 ≤ v ^ 8 := by positivity
    nlinarith
  nlinarith

theorem self_le_sum_log_primes_four_mul {x : ℝ} (hx : 10 ^ 6 ≤ x) :
    x ≤ ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log p := by
  classical
  have hXLower := self_le_theta_four_mul_sub_theta hx
  have hx0 : 0 ≤ x := by linarith
  unfold Chebyshev.theta at hXLower
  set A := (Finset.Ioc 0 ⌊4 * x⌋₊).filter Nat.Prime with hA
  have hsplit := Finset.sum_filter_add_sum_filter_not A (fun p => p ≤ ⌊x⌋₊) fun p => Real.log p
  have hFilterEqPrimeIoc : A.filter (fun p => p ≤ ⌊x⌋₊) = (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [hA, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h0, -⟩, hp⟩, hle⟩
      exact ⟨⟨h0, hle⟩, hp⟩
    · rintro ⟨⟨h0, hle⟩, hp⟩
      refine ⟨⟨⟨h0, le_trans hle (Nat.floor_le_floor (by linarith))⟩, hp⟩, hle⟩
  rw [hFilterEqPrimeIoc] at hsplit
  have hsub : A.filter (fun p => ¬ p ≤ ⌊x⌋₊) ⊆
      (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)) := by
    intro p hp
    simp only [hA, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hp ⊢
    obtain ⟨⟨⟨-, hle⟩, hpr⟩, hnot⟩ := hp
    refine ⟨by omega, hpr, ?_⟩
    push_neg at hnot
    have := Nat.lt_floor_add_one x
    have h' : (⌊x⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hnot
    linarith
  have hmono : ∑ p ∈ A.filter (fun p => ¬ p ≤ ⌊x⌋₊), Real.log p ≤
      ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  linarith

end ZeroEstimates.PrimeLogIntervalBounds
