import P.Consequences.A.AbcCorollaryBoundsAndImplications

open ArithmeticResults StatementData Filter

namespace SimplePrimeDivisors

/-- The product of the primes that divide `m` exactly once. -/
def simplePart (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors with ¬ p ^ 2 ∣ m, p

-- Project 05 · P.M66015 · lines 10–24 and 35–39 · adapted
-- Compare the exponent of each prime instead of passing to a 2-full multiple.
theorem radical_sq_le {m : ℕ} (hm : m ≠ 0) : abcRadical m ^ 2 ≤ m * simplePart m := by
  have factor : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
    (Nat.prod_factorization_pow_eq_self hm).symm
  have split : m * simplePart m =
      ∏ p ∈ m.primeFactors, p ^ m.factorization p * (if ¬ p ^ 2 ∣ m then p else 1) := by
    rw [Finset.prod_mul_distrib, ← factor, simplePart, Finset.prod_filter]
  rw [split, abcRadical, ← Finset.prod_pow]
  refine Finset.prod_le_prod fun p hp => ?_
  have prime := Nat.prime_of_mem_primeFactors hp
  split_ifs with twice
  · rw [mul_one]
    exact Nat.pow_le_pow_right prime.pos ((prime.pow_dvd_iff_le_factorization hm).1 twice)
  · have once : 1 ≤ m.factorization p :=
      (prime.dvd_iff_one_le_factorization hm).1 (Nat.dvd_of_mem_primeFactors hp)
    rw [sq]
    exact Nat.mul_le_mul_right p (by simpa using Nat.pow_le_pow_right prime.pos once)

-- Project 05 · P.M66015 · lines 31–52 · adapted
-- The source takes θ = 3/4 and bounds the product of all simple primes.
theorem simplePart_lower {m : ℕ} (hm : m ≠ 0) {c θ : ℝ} (hc : 0 < c)
    (lower : c * (m : ℝ) ^ θ ≤ abcRadical m) :
    c ^ 2 * (m : ℝ) ^ (2 * θ - 1) ≤ simplePart m := by
  have pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have upper : (abcRadical m : ℝ) ^ 2 ≤ m * simplePart m := by exact_mod_cast radical_sq_le hm
  have power : (m : ℝ) * (m : ℝ) ^ (2 * θ - 1) = ((m : ℝ) ^ θ) ^ 2 := by
    rw [← Real.rpow_mul_natCast pos.le, show θ * (2 : ℕ) = 1 + (2 * θ - 1) by push_cast; ring,
      Real.rpow_add pos, Real.rpow_one]
  refine le_of_mul_le_mul_left ?_ pos
  calc (m : ℝ) * (c ^ 2 * (m : ℝ) ^ (2 * θ - 1)) = (c * (m : ℝ) ^ θ) ^ 2 := by
        rw [mul_left_comm, power, mul_pow]
    _ ≤ (abcRadical m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) lower 2
    _ ≤ m * simplePart m := upper

/-- Primes that divide some term of the sequence exactly once. -/
def simplePrimes (a : ℕ → ℕ) : Set ℕ := {p | p.Prime ∧ ∃ n, p ∣ a n ∧ ¬ p ^ 2 ∣ a n}

-- Project 05 · P.M66015 · lines 26–59 · adapted
-- Any exponent above 1/2 works, for any sequence of positive integers tending to infinity.
theorem infinite_simplePrimes {a : ℕ → ℕ} (pos : ∀ n, a n ≠ 0) (grow : Tendsto a atTop atTop)
    {c θ : ℝ} (hc : 0 < c) (half : 1 / 2 < θ)
    (lower : ∀ n, c * (a n : ℝ) ^ θ ≤ abcRadical (a n)) : (simplePrimes a).Infinite := by
  intro finite
  let P := ∏ p ∈ finite.toFinset, p
  have bounded (n : ℕ) : simplePart (a n) ≤ P := by
    refine Finset.prod_le_prod_of_subset_of_one_le (fun p hp => ?_) fun p hp _ => ?_
    · obtain ⟨mem, once⟩ := Finset.mem_filter.1 hp
      exact finite.mem_toFinset.2
        ⟨Nat.prime_of_mem_primeFactors mem, n, Nat.dvd_of_mem_primeFactors mem, once⟩
    · exact (finite.mem_toFinset.1 hp).1.one_le
  have unbounded : Tendsto (fun n => c ^ 2 * (a n : ℝ) ^ (2 * θ - 1)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith)).comp
      (tendsto_natCast_atTop_atTop.comp grow)).const_mul_atTop (by positivity)
  obtain ⟨n, large⟩ := (unbounded.eventually_gt_atTop (P : ℝ)).exists
  exact (large.trans_le (simplePart_lower (pos n) hc (lower n))).not_ge
    (by exact_mod_cast bounded n)

-- Project 05 · P.M66015 · lines 26–59 · adapted
-- The first hypothesis, the bound for k-full numbers, is not needed.
theorem fibonacci : SimpleFibPrimesOfRadicalLower := by
  intro _ lower
  obtain ⟨c, hc, bound⟩ := lower (1 / 4) (by norm_num)
  have grow : Tendsto (fun n => Nat.fib (n + 2)) atTop atTop :=
    Nat.fib_add_two_strictMono.tendsto_atTop
  refine (infinite_simplePrimes (fun n => (Nat.fib_pos.2 (by omega)).ne') grow hc
    (θ := 1 - 1 / 4) (by norm_num) fun n => bound (n + 2) (by omega)).mono ?_
  rintro p ⟨prime, n, once⟩
  exact ⟨prime, n + 2, once⟩

-- The same inequality read one Fibonacci number at a time.
theorem fibonacci_simplePart (lower : FibonacciRadicalLowerBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, 1 ≤ n → c * (Nat.fib n : ℝ) ^ (1 - ε) ≤ simplePart (Nat.fib n) := by
  obtain ⟨c, hc, bound⟩ := lower (ε / 2) (half_pos hε)
  refine ⟨c ^ 2, by positivity, fun n hn => ?_⟩
  have h := simplePart_lower (Nat.fib_pos.2 hn).ne' hc (bound n hn)
  rwa [show 2 * (1 - ε / 2) - 1 = 1 - ε by ring] at h

end SimplePrimeDivisors
