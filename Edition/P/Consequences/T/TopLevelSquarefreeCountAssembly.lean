/- Reading edition
P.M15945 · Counting power-free values of f in a short interval, under a radical bound

Let k ≥ 2, and let a and b be natural numbers, which may be zero. An integer is power-free of
order k if it is nonzero and no p^k with p prime divides it. Let f be an integer polynomial
that is separable over ℚ, of degree d, with all coefficients at most H in absolute value, and
assume the radical bound of P.M82597. Let c be the density from P.M45160. Let N₀ be the
explicit threshold, which depends on d, H, k, a, b and the function K of the radical bound. If
N ≥ N₀ and L ≤ N ≤ L^(a + 1), then

  | #{N < m ≤ N + L : f(m) is power-free of order k} − c L | ≤ L / (b + 1).

So the interval may be as short as about N^(1/(a + 1)).

The proof fixes the cutoff z = B(d, H) + 18 (d + 1)(b + 1) of P.M50122 and compares the count
with the number A of m for which no p^k with p ≤ z divides f(m). There are three errors.

  1. A differs from L P_z by at most 4^(kz) (P.M07883). The last summand of N₀ is
     (3(b + 1) 4^(kz))^(a + 1), and N ≤ L^(a + 1), so 4^(kz) ≤ L / (3(b + 1))
     (lines 22–27 and 78–81).
  2. 0 ≤ (P_z − c) L ≤ d L / z ≤ L / (18(b + 1)) by P.M45160 (lines 84–89).
  3. A counts every power-free value (lines 43–49). If it counts any other m, then p² ∣ f(m) for
     some prime p > z. For f(m) ≠ 0 this is because k ≥ 2, and for f(m) = 0 every prime will do
     (lines 50–75). By P.M50122 there are at most L / (3(b + 1)) such m.

Errors 1 and 3 can lower the count by at most 2L / (3(b + 1)). Errors 1 and 2 can raise it by at
most L / (3(b + 1)) + L / (18(b + 1)). Both are at most L / (b + 1) (lines 90–99).

The theorem here takes three sieve statements as hypotheses: the bounds used for the errors 1,
2 and 3. P.M40526 supplies them (lines 50–55). Its result still assumes the radical bound for
K. For f = X and k = 2 the density is 6/π² (P.M01540), so under the same assumption one gets a
count of squarefree numbers in short intervals.
-/

module

public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset

private lemma eighteen_bound_le_depth (d H b : ℕ) : 18 * (d + 1) * (b + 1) ≤ univariatePrimeCutoff d H b :=
  Nat.le_add_left _ _

private lemma discBound_add_deg_le_depth (d H b : ℕ) :
    univariateBezoutBound d H + d ≤ univariatePrimeCutoff d H b := by
  unfold univariatePrimeCutoff
  have : d ≤ 18 * (d + 1) * (b + 1) := by nlinarith
  omega

private lemma depth_power_le_length (K : ℕ → ℕ → ℕ → ℕ) {d H k a b N L : ℕ}
    (hN : powerFreeIntervalThreshold K d H k a b ≤ N) (hNLe : N ≤ L ^ (a + 1)) :
    3 * (b + 1) * 4 ^ (k * univariatePrimeCutoff d H b) ≤ L := by
  have h : (3 * (b + 1) * 4 ^ (k * univariatePrimeCutoff d H b)) ^ (a + 1) ≤ L ^ (a + 1) :=
    le_trans (le_trans (Nat.le_add_left _ _) hN) hNLe
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero a)).1 h

open scoped Classical in
theorem top_level_count_assembly : PowerFreeCountFromSieveEstimates := by
  intro hEulerTail hCountBound hSBound K hK f hf H hH k hk a b N L hN hNLe hLLeN
  have hDegBound := discBound_add_deg_le_depth f.natDegree H b
  have hE2 := eighteen_bound_le_depth f.natDegree H b
  have hper := depth_power_le_length K hN hNLe
  obtain ⟨hDiffNonneg4, hDiffLe2⟩ := hEulerTail f hf H hH k hk (univariatePrimeCutoff f.natDegree H b) hDegBound
  have hSApplied := hSBound K hK f hf H hH a b N L (le_trans (Nat.le_add_right _ _) hN) hNLe hLLeN
  have hE := abs_le.1 (hCountBound f k (univariatePrimeCutoff f.natDegree H b) N L)
  set z := univariatePrimeCutoff f.natDegree H b with hz
  set d := f.natDegree with hd
  set P : ℝ := ∏ p ∈ (range (z + 1)).filter Nat.Prime,
    (1 - (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k) with hP
  set c := powerFreeDensity2 f k with hc
  have hCountLe : (powerFreeIntervalCount f k N L : ℝ) ≤
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) := by
    unfold powerFreeIntervalCount
    refine Nat.cast_le.2 (card_le_card fun m hm => ?_)
    simp only [mem_filter] at hm ⊢
    exact ⟨hm.1, fun p hp => hm.2.2 p hp.2⟩
  have hSieveLe : (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) ≤ (powerFreeIntervalCount f k N L : ℝ) +
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) := by
    suffices key : #{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} ≤ #{m ∈ Ioc (N : ℤ) (N + L) | IsPowerFree k (f.eval m)} +
        #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} by
      unfold powerFreeIntervalCount
      exact_mod_cast key
    refine le_trans (card_le_card fun m hm => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hm ⊢
    obtain ⟨hmMem, hmProp⟩ := hm
    by_cases hpf : IsPowerFree k (f.eval m)
    · exact Or.inl ⟨hmMem, hpf⟩
    · refine Or.inr ⟨hmMem, ?_⟩
      by_cases h0 : f.eval m = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ f.eval m := by
          by_contra hNonzero
          push Not at hNonzero
          exact hpf ⟨h0, hNonzero⟩
        obtain ⟨p, hp, hpDvd⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) hpDvd⟩
        by_contra hpz
        push Not at hpz
        exact hmProp p ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩ hpDvd
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hLNonneg : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hPerLe : 3 * ((b : ℝ) + 1) * 4 ^ (k * z) ≤ L := by exact_mod_cast hper
  have h4 : (4 : ℝ) ^ (k * z) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hZLower4 : 18 * ((d : ℝ) + 1) * ((b : ℝ) + 1) ≤ z := by exact_mod_cast hE2
  have hzpos : (0 : ℝ) < z := lt_of_lt_of_le (by positivity) hZLower4
  have hRatioLe : (d : ℝ) / z * L ≤ (L : ℝ) / (18 * ((b : ℝ) + 1)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos (by positivity)]
    have : 18 * (d : ℝ) * ((b : ℝ) + 1) ≤ z := by nlinarith
    nlinarith
  have hDiffMulLe : (P - c) * L ≤ (d : ℝ) / z * L := mul_le_mul_of_nonneg_right hDiffLe2 hLNonneg
  have hDiffMulNonneg : 0 ≤ (P - c) * L := mul_nonneg hDiffNonneg4 hLNonneg
  have hDivThree : (L : ℝ) / (3 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 3 := by
    rw [div_div, mul_comm (3 : ℝ)]
  have hDivEighteen : (L : ℝ) / (18 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 18 := by
    rw [div_div, mul_comm (18 : ℝ)]
  have hLP : (L : ℝ) * P = c * L + (P - c) * L := by ring
  rw [hDivThree] at h4 hSApplied
  rw [hDivEighteen] at hRatioLe
  rw [abs_le]
  constructor <;> linarith

end ArithmeticResults.PolynomialSieveBounds
