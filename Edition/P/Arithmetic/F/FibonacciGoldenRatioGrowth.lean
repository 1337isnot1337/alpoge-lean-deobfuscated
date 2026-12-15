/- Reading edition
Uses the golden ratio quadratic identity and strong induction to bound positive-index
Fibonacci numbers between one third of the corresponding golden ratio power and that
power.
-/

module
public import P.Arithmetic.F.FibonacciPrimitivePrimeCountingFramework

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

namespace FibGoldenRatioBounds

private lemma golden_ratio_sq_eq_add_one : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith [h]

private lemma one_le_golden_ratio : 1 ≤ (1 + Real.sqrt 5) / 2 := by
  nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private lemma golden_ratio_le_two : (1 + Real.sqrt 5) / 2 ≤ 2 := by
  have h : Real.sqrt 5 ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

private lemma fib_succ_le_golden_ratio_pow (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simpa using one_le_golden_ratio
    | k + 2, ih =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      rw [show k + 2 + 1 = (k + 1) + 2 by ring, Nat.fib_add_two, Nat.cast_add, pow_add,
        golden_ratio_sq_eq_add_one]
      have hpos : 0 ≤ ((1 + Real.sqrt 5) / 2) ^ k := pow_nonneg (by linarith [one_le_golden_ratio]) k
      rw [pow_succ] at h1
      nlinarith

private lemma golden_ratio_pow_le_fib_add_two (n : ℕ) :
    ((1 + Real.sqrt 5) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ =>
      have : Nat.fib 3 = 2 := rfl
      rw [this]
      simpa using golden_ratio_le_two
    | k + 2, ih =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      rw [show k + 2 + 2 = (k + 2) + 2 by ring, Nat.fib_add_two, Nat.cast_add, pow_add, golden_ratio_sq_eq_add_one]
      rw [pow_succ] at h1
      nlinarith

end FibGoldenRatioBounds

open FibGoldenRatioBounds in
theorem fib_golden_ratio_bounds : FibGoldenRatioBounds := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · rcases m with _ | k
    · have := golden_ratio_le_two
      simp
      linarith
    · have hk := golden_ratio_pow_le_fib_add_two k
      have hsq : ((1 + Real.sqrt 5) / 2) ^ 2 ≤ 3 := by
        rw [golden_ratio_sq_eq_add_one]
        linarith [golden_ratio_le_two]
      have hpos : 0 ≤ ((1 + Real.sqrt 5) / 2) ^ k := pow_nonneg (by linarith [one_le_golden_ratio]) k
      have hF : (0 : ℝ) ≤ Nat.fib (k + 2) := Nat.cast_nonneg _
      rw [show k + 1 + 1 = k + 2 by ring, pow_add]
      calc ((1 + Real.sqrt 5) / 2) ^ k * ((1 + Real.sqrt 5) / 2) ^ 2
          ≤ Nat.fib (k + 2) * 3 := mul_le_mul hk hsq (by positivity) hF
        _ = 3 * Nat.fib (k + 2) := by ring
  · calc (Nat.fib (m + 1) : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ m := fib_succ_le_golden_ratio_pow m
      _ ≤ ((1 + Real.sqrt 5) / 2) ^ (m + 1) := pow_le_pow_right₀ one_le_golden_ratio (by omega)

end ArithmeticCore.ExplicitTowerInstances
