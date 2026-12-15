import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Primes left after removing the exceptional sets

For J ≥ 361² the interval [J¹⁰, 2J¹⁰] supplies at least J⁹ primes.
We can therefore remove up to a fiftieth of the count plus J⁵ primes
and still retain at least J⁹/2. The estimate comes from bounding the
central binomial coefficient from both sides.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Finset

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M23878 · lines 10–38
def dyadicPrimes (n : ℕ) : Finset ℕ := (Ioc n (2 * n)).filter Nat.Prime

/-- Split the primes at √(2n). Above it, each exponent is at most one. -/
theorem smallPrimeProduct_le {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ range (2 * n / 3 + 1), p ^ n.centralBinom.factorization p
      ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have two_n_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) hn
  let S := {p ∈ range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have hS : ∏ x ∈ S, f x = ∏ x ∈ range (2 * n / 3 + 1), f x := by
    refine prod_filter_of_ne fun p _ h => ?_
    contrapose h
    dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
  rw [← hS, ← prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
  apply mul_le_mul'
  · refine (prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact Nat.pow_factorization_choose_le two_n_pos
    have hcard : (Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [prod_const]
    refine pow_right_mono₀ two_n_pos ((card_le_card fun x hx => ?_).trans hcard.le)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_Icc.mpr ⟨(mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hp
      refine (pow_right_mono₀ (mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
    refine prod_le_prod_of_subset_of_one_le (filter_subset _ _) ?_
    exact fun p hp _ => (mem_filter.1 hp).2.one_lt.le

-- Project 11 · P.M23878 · lines 40–71
/-- For 2n/3 < p ≤ n the prime exponent vanishes. This leaves the primes in (n,2n]. -/
theorem centralBinom_le_prime_count {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ (dyadicPrimes n).card := by
  have hn_pos : 0 < n := by omega
  let f x := x ^ n.centralBinom.factorization x
  have hdisj : Disjoint (range (2 * n / 3 + 1)) (dyadicPrimes n) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    have h1 := mem_range.1 hp
    have h2 := (mem_Ioc.1 (mem_filter.1 hp').1).1
    omega
  have hsplit : n.centralBinom = ∏ p ∈ range (2 * n / 3 + 1) ∪ dyadicPrimes n, f p := by
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply prod_subset
    · intro p hp
      rcases mem_union.1 hp with h | h
      · have := mem_range.1 h
        exact mem_range.2 (by omega)
      · have := (mem_Ioc.1 (mem_filter.1 h).1).2
        exact mem_range.2 (by omega)
    intro p hp hp'
    rw [mem_union, not_or, mem_range] at hp'
    have hp2 := mem_range.1 hp
    dsimp only [f]
    by_cases hprime : p.Prime
    · have hpn : p ≤ n := by
        by_contra hlt
        exact hp'.2 (mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, hprime⟩)
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn (by omega), pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hprime, pow_zero]
  rw [hsplit, prod_union hdisj]
  refine mul_le_mul' (smallPrimeProduct_le hn_pos) ?_
  refine (prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans (by rw [prod_const])
  exact Nat.pow_factorization_choose_le (by omega)

-- Project 11 · P.M23878 · lines 73–93
theorem log_count_lower {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) / 3 ≤ (Nat.sqrt (2 * n) + (dyadicPrimes n).card + 1 : ℝ) * Real.log (2 * n) := by
  set k := (dyadicPrimes n).card
  set r := Nat.sqrt (2 * n)
  have h1 : 4 ^ (n - 2 * n / 3) * 4 ^ (2 * n / 3) ≤ (2 * n) ^ (r + k + 1) * 4 ^ (2 * n / 3) :=
    calc 4 ^ (n - 2 * n / 3) * 4 ^ (2 * n / 3) = 4 ^ n := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 * n * n.centralBinom := Nat.four_pow_le_two_mul_self_mul_centralBinom n (by omega)
      _ ≤ 2 * n * ((2 * n) ^ r * 4 ^ (2 * n / 3) * (2 * n) ^ k) := by gcongr; exact centralBinom_le_prime_count (by omega)
      _ = (2 * n) ^ (r + k + 1) * 4 ^ (2 * n / 3) := by ring
  have h2 : 4 ^ (n - 2 * n / 3) ≤ (2 * n) ^ (r + k + 1) := Nat.le_of_mul_le_mul_right h1 (by positivity)
  have h3 : (4 : ℝ) ^ (n - 2 * n / 3) ≤ (2 * n) ^ (r + k + 1) := by exact_mod_cast h2
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow, Real.log_pow] at h4
  have log_four : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have h5 : (n : ℝ) ≤ 3 * ((n - 2 * n / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n - 2 * n / 3))
  push_cast at h4
  have mul_log_four : ((n - 2 * n / 3 : ℕ) : ℝ) ≤ ((n - 2 * n / 3 : ℕ) : ℝ) * Real.log 4 :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) log_four
  linarith

-- Project 11 · P.M23878 · lines 95–126
/-- If there are too few primes, the logarithmic bound forces (2n)^(1/20) ≤ 360. -/
theorem dyadic_count_lower {n : ℕ} {y : ℝ} (hy : 361 ^ 2 ≤ y) (hn : y ^ 10 ≤ 2 * n) :
    y ^ 9 ≤ (dyadicPrimes n).card := by
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ^ 20 = 2 * n :=
    ⟨(2 * n : ℝ) ^ ((20 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow (by positivity) (by norm_num)⟩
  have hy_le : y ≤ u ^ 2 :=
    le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by rw [← pow_mul, hu]; exact hn)
  have hu1 : 361 ≤ u := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hu0 (hy.trans hy_le)
  have hu_one : 1 ≤ u := by linarith
  have hn_four : 4 ≤ n := by
    have : (8 : ℝ) ≤ 2 * n := by rw [← hu]; exact le_trans (by linarith) (le_self_pow₀ hu_one (by norm_num))
    exact_mod_cast (by linarith : (4 : ℝ) ≤ n)
  have sqrt_le : (Nat.sqrt (2 * n) : ℝ) ≤ u ^ 18 := by
    have h1 : (Nat.sqrt (2 * n) : ℝ) ^ 2 ≤ (u ^ 10) ^ 2 := by
      rw [← pow_mul, hu]; exact_mod_cast Nat.sqrt_le' (2 * n)
    exact (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1).trans (pow_le_pow_right₀ hu_one (by norm_num))
  have log_upper : Real.log (2 * n) ≤ 20 * u := by
    rw [← hu, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
    push_cast
    linarith
  have log_nonneg : 0 ≤ Real.log (2 * n) := by rw [← hu]; exact Real.log_nonneg (one_le_pow₀ hu_one)
  by_contra hlt
  have hk : ((dyadicPrimes n).card : ℝ) ≤ u ^ 18 :=
    (not_le.1 hlt).le.trans ((pow_le_pow_left₀ hy0 hy_le 9).trans_eq (by ring))
  have pow_ge_one : 1 ≤ u ^ 18 := one_le_pow₀ hu_one
  have upper : (n : ℝ) / 3 ≤ 3 * u ^ 18 * (20 * u) :=
    (log_count_lower hn_four).trans (mul_le_mul (by linarith) log_upper log_nonneg (by positivity))
  have pow_pos' : 0 < u ^ 19 := by positivity
  have : u ^ 19 * u ≤ u ^ 19 * 360 := by nlinarith
  have := le_of_mul_le_mul_left this pow_pos'
  linarith

-- Project 11 · P.M48730 · line 57
abbrev primeCount (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card

-- Project 11 · P.M23956 · lines 54–55
def primeWindow (J : ℝ) : Finset Nat.Primes :=
  ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

-- Project 11 · P.M70215 · lines 8–24
def PrimeWindowLower : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (primeCount J : ℝ)

def PrimeWindowPruning : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (primeCount J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((primeWindow J) \ B).card ∧
    ∀ P ∈ primeWindow J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧
      ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J

def PrimePruningReduction : Prop := PrimeWindowLower → PrimeWindowPruning

private theorem card_primeWindow (J : ℝ) : (primeWindow J).card = primeCount J :=
  (Finset.card_subtype Nat.Prime _).trans (by simp [primeCount, Finset.filter_filter])

private theorem primeWindow_bounds {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ primeWindow J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  exact ⟨h₁, Nat.ceil_le.1 h₁, (Nat.le_floor_iff (by positivity)).1 h₂⟩

-- Project 11 · P.M70215 · lines 26–41
theorem primeWindow_lower : PrimeWindowLower := by
  intro J hJ
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ (le_trans (by norm_num) hJ)
  set m := ⌊J ^ 10⌋₊
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (by positivity)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hsub : dyadicPrimes m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_Ioc.1 hq
    have h₁ : (m : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq₁
    have h₂ : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq₂
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
  exact (dyadic_count_lower hJ (by linarith)).trans
    (Nat.cast_le.2 (Finset.card_le_card hsub))

-- Project 11 · P.M70215 · lines 43–64
theorem prune_primeWindow : PrimePruningReduction := by
  intro hW J hJ B hB
  have h₁ : (1 : ℝ) ≤ J := le_trans (by norm_num) hJ
  have J_pow_pos : (0 : ℝ) < J ^ 10 := by positivity
  refine ⟨?_, fun P hP => ?_⟩
  · have hr : (primeCount J : ℝ) ≤ ((primeWindow J \ B).card : ℝ) + B.card := by
      rw [← card_primeWindow]
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h₄ : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h₁ (by norm_num))
    have h₅ : 3 * J ^ 5 ≤ J ^ 9 :=
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := by gcongr
        _ = J ^ 9 := by ring
    linarith [hW J hJ]
  · obtain ⟨hc, hA, hB₂⟩ := primeWindow_bounds hP
    refine ⟨hA, hB₂, hc, ?_⟩
    have hl : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log (P : ℕ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log (J_pow_pos.trans_le hA) hB₂
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul two_ne_zero J_pow_pos.ne', Real.log_pow]
        push_cast
        ring
      _ ≤ 11 * Real.log J := by linarith

end RationalAbcReading.Preliminary
