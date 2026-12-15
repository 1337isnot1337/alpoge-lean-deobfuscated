/- Reading edition
Uses uniqueness of primitive Fibonacci indices and golden ratio growth to convert an index
density bound into at least log X / 10 qualifying primes up to X.
-/

module
public import P.Arithmetic.F.FibonacciPrimeDensityThresholds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults ArithmeticCore.ExplicitTowerInstances

namespace FibPrimeCountFromIndexDensity

private lemma simple_primitive_fib_divisor_index_unique {p n n' : ℕ} (hn : 1 ≤ n) (h : IsSimplePrimitiveFibDivisor p n)
    (h' : IsSimplePrimitiveFibDivisor p n') (hle : n ≤ n') : n = n' := by
  by_contra hNonzero
  exact h'.2.2.2 n hn (lt_of_le_of_ne hle hNonzero) h.2.1

private lemma primitive_fib_index_unique {p n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (h : IsSimplePrimitiveFibDivisor p n) (h' : IsSimplePrimitiveFibDivisor p n') : n = n' := by
  rcases le_total n n' with hle | hle
  · exact simple_primitive_fib_divisor_index_unique hn h h' hle
  · exact (simple_primitive_fib_divisor_index_unique hn' h' h hle).symm

private lemma golden_ratio_bounds : 1 < (1 + Real.sqrt 5) / 2 ∧ (1 + Real.sqrt 5) / 2 ≤ 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma log_golden_ratio_bounds :
    0 < Real.log ((1 + Real.sqrt 5) / 2) ∧ Real.log ((1 + Real.sqrt 5) / 2) ≤ 1 := by
  obtain ⟨h1, h2⟩ := golden_ratio_bounds
  refine ⟨Real.log_pos h1, ?_⟩
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + Real.sqrt 5) / 2)
  linarith

private lemma fib_index_count_le_prime_count {X N : ℕ}
    (hW : ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → IsSimplePrimitiveFibDivisor p n →
      ¬ p ^ 2 ∣ Nat.fib (fibPrimeIndex p))
    (hG : FibGoldenRatioBounds) (hN : ((1 + Real.sqrt 5) / 2) ^ N ≤ (X : ℝ)) :
    {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsSimplePrimitiveFibDivisor p n}.ncard ≤
      {p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (fibPrimeIndex p)}.ncard := by
  classical
  let f : ℕ → ℕ := fun n =>
    if h : ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsSimplePrimitiveFibDivisor p n then h.choose else 0
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ ((Set.finite_Iic X).subset fun p hp => hp.1)
  · rintro n ⟨hn1, hnN, hex⟩
    have hf : f n = hex.choose := dite_eq_left hex
    obtain ⟨hp2, hFifth, hpe⟩ := hex.choose_spec
    rw [hf]
    refine ⟨?_, hpe.1, hFifth, hW _ _ hp2 hFifth hpe⟩
    have hle : hex.choose ≤ Nat.fib n := Nat.le_of_dvd (Nat.fib_pos.mpr hn1) hpe.2.1
    have hFiberSum : (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n := (hG n hn1).2
    have hPowBound8 : ((1 + Real.sqrt 5) / 2) ^ n ≤ ((1 + Real.sqrt 5) / 2) ^ N :=
      pow_le_pow_right₀ golden_ratio_bounds.1.le hnN
    have hcast : (hex.choose : ℝ) ≤ Nat.fib n := by exact_mod_cast hle
    exact_mod_cast (show (hex.choose : ℝ) ≤ X by linarith)
  · rintro n ⟨hn1, -, hex⟩ n' ⟨hOneLeN2, -, hex'⟩ heq
    have hf : f n = hex.choose := dite_eq_left hex
    have hf' : f n' = hex'.choose := dite_eq_left hex'
    have hpe := hex.choose_spec.2.2
    have hEvalPe := hex'.choose_spec.2.2
    rw [hf, hf'] at heq
    rw [heq] at hpe
    exact primitive_fib_index_unique hn1 hOneLeN2 hpe hEvalPe

end FibPrimeCountFromIndexDensity

open FibPrimeCountFromIndexDensity in
theorem fib_prime_count_of_index_density : FibPrimeCountFromIndexDensity := by
  intro N₀ hCount hW hG X hX
  obtain ⟨hφ1, hφ2⟩ := golden_ratio_bounds
  obtain ⟨hlog, hLogBound2⟩ := log_golden_ratio_bounds
  have hXLe : (2 : ℝ) ^ (N₀ + 2) ≤ X := by exact_mod_cast hX
  have hPos3 : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hXLe
  have hX1 : (1 : ℝ) ≤ X := le_trans (one_le_pow₀ (by norm_num)) hXLe
  have hLogXLe : 0 ≤ Real.log X := Real.log_nonneg hX1
  set L := Real.log X / Real.log ((1 + Real.sqrt 5) / 2) with hL
  have hLLower2 : ((N₀ + 2 : ℕ) : ℝ) ≤ L := by
    rw [hL, le_div_iff₀ hlog, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    calc ((1 + Real.sqrt 5) / 2) ^ (N₀ + 2) ≤ 2 ^ (N₀ + 2) :=
          pow_le_pow_left₀ (by linarith) hφ2 _
      _ ≤ X := hXLe
  push_cast at hLLower2
  have hLogL : Real.log X ≤ L := by
    rw [hL, le_div_iff₀ hlog]
    nlinarith
  have hNLe : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hLocalData8 : L < ⌊L⌋₊ + 1 := Nat.lt_floor_add_one L
  have hN₀ : N₀ ≤ ⌊L⌋₊ := by
    have : (N₀ : ℝ) < ⌊L⌋₊ := by linarith
    exact_mod_cast this.le
  have hGoldenLe : ((1 + Real.sqrt 5) / 2) ^ ⌊L⌋₊ ≤ (X : ℝ) := by
    have h1 : (⌊L⌋₊ : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) ≤ Real.log X :=
      (le_div_iff₀ hlog).mp hNLe
    rw [← Real.log_pow] at h1
    exact (Real.log_le_log_iff (by positivity) hPos3).mp h1
  have hle : ({n : ℕ | 1 ≤ n ∧ n ≤ ⌊L⌋₊ ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsSimplePrimitiveFibDivisor p n}.ncard : ℝ)
      ≤ ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (fibPrimeIndex p)}.ncard : ℝ) := by
    exact_mod_cast fib_index_count_le_prime_count hW hG hGoldenLe
  have hc := hCount _ hN₀
  push_cast
  linarith

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
