import Notes.FibonacciRadical.RadicalBound

/-!
# From the radical bound to primes that divide exactly once

If `m` has a large radical, it cannot be a square times a product of small primes.
-/

open AbcInequalityRationals.AbcStatement Filter

namespace FibonacciRadical

/-- Some prime above `y` divides `m`, and its square does not. -/
def HasSimplePrimeAbove (y m : ℕ) : Prop := ∃ p, p.Prime ∧ y < p ∧ p ∣ m ∧ ¬ p ^ 2 ∣ m

-- Project 05 · P.M41851 · lines 18–34 · adapted
-- The source multiplies by gcd(m, y#) and applies the bound for 2-full numbers.
/-- A prime up to `y` gets its missing factor from the primorial of `y`. A larger prime
already divides `m` twice. -/
theorem radical_sq_dvd {m y : ℕ} (none : ¬ HasSimplePrimeAbove y m) :
    naturalRadical m ^ 2 ∣ m * primorial y := by
  rw [naturalRadical, ← Finset.prod_pow]
  refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq ne => ?_) fun p hp => ?_
  · exact Nat.coprime_iff_isRelPrime.1 <| ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).2 ne).pow 2 2
  · have prime := Nat.prime_of_mem_primeFactors hp
    have div := Nat.dvd_of_mem_primeFactors hp
    by_cases twice : p ^ 2 ∣ m
    · exact twice.mul_right _
    · have small : p ≤ y := not_lt.1 fun large => none ⟨p, prime, large, div, twice⟩
      rw [sq]
      exact mul_dvd_mul div (prime.dvd_primorial_iff.2 small)

/-- A radical above the square root of `m` by a factor depending on `y` forces a simple prime
above `y`. -/
theorem simple_prime_of_radical {m y : ℕ} (hm : 0 < m) {C θ : ℝ}
    (bound : (m : ℝ) ^ θ ≤ C * naturalRadical m) (large : C ^ 2 * 4 ^ y < (m : ℝ) ^ (2 * θ - 1)) :
    HasSimplePrimeAbove y m := by
  by_contra none
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  have square : (naturalRadical m : ℝ) ^ 2 ≤ m * 4 ^ y := by
    exact_mod_cast (Nat.le_of_dvd (Nat.mul_pos hm (primorial_pos y)) (radical_sq_dvd none)).trans
      (Nat.mul_le_mul_left m (primorial_le_four_pow y))
  have power : (m : ℝ) ^ (2 * θ - 1) * m = ((m : ℝ) ^ θ) ^ 2 := by
    rw [← Real.rpow_add_one pos.ne', ← Real.rpow_mul_natCast pos.le]
    congr 1
    push_cast
    ring
  refine large.not_ge (le_of_mul_le_mul_right ?_ pos)
  calc (m : ℝ) ^ (2 * θ - 1) * m = ((m : ℝ) ^ θ) ^ 2 := power
    _ ≤ (C * naturalRadical m) ^ 2 := by gcongr
    _ = C ^ 2 * (naturalRadical m : ℝ) ^ 2 := by ring
    _ ≤ C ^ 2 * (m * 4 ^ y) := by gcongr
    _ = C ^ 2 * 4 ^ y * m := by ring

/-- One abc inequality with `ε < 1/3` is enough: the largest simple prime of `F n` tends to
infinity with `n`. -/
theorem eventually_simple_prime {ε K : ℝ} (hε : 0 < ε) (third : ε < 1 / 3)
    (abc : NaturalInequalityAt ε K) (y : ℕ) :
    ∀ᶠ n in atTop, HasSimplePrimeAbove y (Nat.fib n) := by
  have exponent : 0 < 2 * ((1 - ε) / (1 + ε)) - 1 := by
    rw [show 2 * ((1 - ε) / (1 + ε)) - 1 = (1 - 3 * ε) / (1 + ε) by field_simp; ring]
    exact div_pos (by linarith) (by linarith)
  have grow : Tendsto (fun n => (Nat.fib n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp <| (tendsto_add_atTop_iff_nat 2).1
      Nat.fib_add_two_strictMono.tendsto_atTop
  filter_upwards [((tendsto_rpow_atTop exponent).comp grow).eventually_gt_atTop
    ((30 * (4 * K / 5) ^ (1 + ε)⁻¹) ^ 2 * 4 ^ y), eventually_ge_atTop 1] with n large hn
  exact simple_prime_of_radical (Nat.fib_pos.2 hn) (radical_bound hε abc hn) large

/-- In particular, infinitely many primes divide some Fibonacci number exactly once. -/
theorem infinite_simple_primes {ε K : ℝ} (hε : 0 < ε) (third : ε < 1 / 3)
    (abc : NaturalInequalityAt ε K) :
    {p : ℕ | p.Prime ∧ ∃ n, p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨y, hy⟩ => ?_
  obtain ⟨n, p, prime, above, div, once⟩ := (eventually_simple_prime hε third abc y).exists
  exact above.not_ge (hy ⟨prime, n, div, once⟩)

/-! ## An explicit index -/

-- Project 05 · P.M41851 · lines 10–16 · adapted
lemma two_pow_le_fib_sq (n : ℕ) : 2 ^ n ≤ Nat.fib (n + 2) ^ 2 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ _ =>
    have double : 2 * Nat.fib (n + 2) ≤ Nat.fib (n + 2 + 2) := by
      have := Nat.fib_add_two (n := n + 2)
      have := Nat.fib_le_fib_succ (n := n + 2)
      omega
    calc 2 ^ (n + 2) = 4 * 2 ^ n := by ring
      _ ≤ 4 * Nat.fib (n + 2) ^ 2 := by gcongr
      _ = (2 * Nat.fib (n + 2)) ^ 2 := by ring
      _ ≤ _ := by gcongr

-- Project 05 · P.M41851 · lines 36–63 · adapted
-- The source uses ε = 1/6 and the index 80 + 8 · log₂ K + 10 · y.
/-- At `ε = 1/7` the radical bound has exponent `3/4`, so the fourth power of `C` and `16 ^ y`
compete with `F n` itself. -/
theorem simple_prime_above {k : ℕ} (abc : NaturalInequalityAt (1 / 7) (2 ^ k)) {y n : ℕ}
    (hn : 42 + 8 * k + 8 * y ≤ n) : HasSimplePrimeAbove y (Nat.fib n) := by
  have pos : 0 < Nat.fib n := Nat.fib_pos.2 (by omega)
  have bound := radical_bound (by norm_num) abc (n := n) (by omega)
  have weak : (Nat.fib n : ℝ) ^ (3 / 4 : ℝ) ≤ 30 * 2 ^ k * naturalRadical (Nat.fib n) := by
    rw [show (1 - 1 / 7) / (1 + 1 / 7) = (3 / 4 : ℝ) by norm_num] at bound
    refine bound.trans ?_
    have large : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    gcongr
    calc (4 * 2 ^ k / 5 : ℝ) ^ (1 + 1 / 7 : ℝ)⁻¹ ≤ (2 ^ k) ^ (1 + 1 / 7 : ℝ)⁻¹ := by
          gcongr
          linarith
      _ ≤ (2 ^ k) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le large (by norm_num)
      _ = 2 ^ k := Real.rpow_one _
  refine simple_prime_of_radical pos weak ?_
  rw [show 2 * (3 / 4 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  refine Real.lt_sqrt_of_sq_lt ?_
  have growth : 2 ^ (40 + 8 * k + 8 * y) ≤ Nat.fib n ^ 2 :=
    (two_pow_le_fib_sq _).trans (Nat.pow_le_pow_left (Nat.fib_mono (by omega)) 2)
  have half : 2 ^ (20 + 4 * k + 4 * y) ≤ Nat.fib n := by
    rw [← Nat.pow_le_pow_iff_left two_ne_zero, ← pow_mul]
    convert growth using 2
    ring
  calc ((30 * 2 ^ k) ^ 2 * 4 ^ y : ℝ) ^ 2 = 810000 * 2 ^ (4 * k + 4 * y) := by
        rw [show (4 : ℝ) ^ y = 2 ^ (2 * y) by rw [pow_mul]; norm_num]
        ring
    _ < 2 ^ 20 * 2 ^ (4 * k + 4 * y) := by gcongr; norm_num
    _ = 2 ^ (20 + 4 * k + 4 * y) := by ring
    _ ≤ Nat.fib n := by exact_mod_cast half

lemma tower_two (x : ℕ) : tower 2 x = 2 ^ 2 ^ x := rfl
lemma tower_three (x : ℕ) : tower 3 x = 2 ^ tower 2 x := rfl

/-- The published constants. Here `tower 2 162 = 2 ^ 2 ^ 162`. -/
theorem explicit_simple_prime (abc : AbcInequalityRationals.Statement) {y n : ℕ}
    (hn : 42 + 8 * tower 2 162 + 8 * y ≤ n) : HasSimplePrimeAbove y (Nat.fib n) := by
  refine simple_prime_above (k := tower 2 162) ?_ hn
  have member := abc 6
  rw [show (1 : ℝ) / ((6 : ℕ) + 1) = 1 / 7 by norm_num, show 12 * 6 + 90 = 162 from rfl,
    tower_three, Nat.cast_pow, Nat.cast_ofNat] at member
  exact member

end FibonacciRadical
