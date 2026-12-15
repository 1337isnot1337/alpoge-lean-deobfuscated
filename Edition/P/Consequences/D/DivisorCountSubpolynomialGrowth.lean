/- Reading edition
P.M84001 · Why is the number of divisors of n at most C n^h for every h > 0?

Here n ≥ 1, and C may depend on h but not on n. If n is the product of the prime powers pᵉ,
then it has ∏(e + 1) divisors, and n^h = ∏ (p^h)ᵉ. The proof compares the two products factor
by factor (source lines 35–47), with x = p^h.

Large primes. Choose N such that p^h ≥ 2 for all p ≥ N (lines 28–29). Then Bernoulli's
inequality gives e + 1 ≤ 2ᵉ ≤ xᵉ, so no constant is needed.

Small primes. For p < N we only know p ≥ 2, so x ≥ 2^h = 1 + η with η = 2^h − 1 > 0. Bernoulli
gives xᵉ ≥ 1 + eη, and
  (1 + 1/η)(1 + eη) = 1 + eη + 1/η + e ≥ e + 1.
So e + 1 ≤ B xᵉ with B = 1 + 1/η (lines 13–24). B does not depend on e or p.

There are at most N primes below N, and B ≥ 1. The constants therefore multiply to at most Bᴺ,
whatever n is (lines 53–57). This gives the result with C = Bᴺ (lines 58–66). For h = 1/2 one
can take N = 4. Then B = 2 + √2 and C = B⁴ ≈ 136.

P.M28789 applies this with h = δ/8.
-/

module

public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

private theorem one_add_mul_le_pow_of_ge {x δ : ℝ} (hδ : 0 ≤ δ) (hx : 1 + δ ≤ x) (e : ℕ) :
    1 + e * δ ≤ x ^ e :=
  (one_add_mul_le_pow (by linarith) e).trans (pow_le_pow_left₀ (by linarith) hx e)

private theorem succ_le_mul_pow {x δ : ℝ} (hδ : 0 < δ) (hx : 1 + δ ≤ x) (e : ℕ) :
    (e + 1 : ℝ) ≤ (1 + δ⁻¹) * x ^ e := by
  have key : (1 + δ⁻¹) * (1 + e * δ) = 1 + e * δ + δ⁻¹ + e := by
    field_simp
    ring
  calc (e + 1 : ℝ) ≤ (1 + δ⁻¹) * (1 + e * δ) := by
        rw [key]
        have : 0 ≤ (e : ℝ) * δ := by positivity
        have : 0 ≤ δ⁻¹ := by positivity
        linarith
    _ ≤ (1 + δ⁻¹) * x ^ e :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_pow_of_ge hδ.le hx e) (by positivity)

theorem divisor_count_le_rpow2 : DivisorCountSubpowerBound2 := by
  intro h hh
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 <|
    ((tendsto_rpow_atTop hh).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)
  have hδ : (0 : ℝ) < 2 ^ h - 1 := sub_pos.2 (Real.one_lt_rpow (by norm_num) hh)
  set B : ℝ := 1 + (2 ^ h - 1)⁻¹
  have hB : 1 ≤ B := le_add_of_nonneg_right (inv_nonneg.2 hδ.le)
  refine ⟨B ^ N, fun n hn => ?_⟩
  have hNNeZero : n ≠ 0 := by omega
  have hfac : ∀ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) ≤
      (if p < N then B else 1) * ((p : ℝ) ^ h) ^ n.factorization p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with hpLt
    · refine succ_le_mul_pow hδ ?_ _
      rw [add_sub_cancel]
      exact Real.rpow_le_rpow (by norm_num) hp2 hh.le
    · have hp1 : 1 + 1 ≤ (p : ℝ) ^ h := by
        rw [one_add_one_eq_two]
        exact hN p (not_lt.1 hpLt)
      have := one_add_mul_le_pow_of_ge zero_le_one hp1 (n.factorization p)
      linarith
  have hProdPowEq : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ h) ^ n.factorization p = (n : ℝ) ^ h := by
    rw [Finset.prod_congr rfl fun p _ => Real.rpow_pow_comm (Nat.cast_nonneg p) h _,
      Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    congr 1
    exact_mod_cast Nat.prod_factorization_pow_eq_self hNNeZero
  have hProdIfLe : ∏ p ∈ n.primeFactors, (if p < N then B else 1) ≤ B ^ N := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    refine pow_le_pow_right₀ hB ((Finset.card_le_card fun p hp => ?_).trans
      (Finset.card_range N).le)
    exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) := by
        rw [Nat.card_divisors hNNeZero]
        push_cast
        rfl
    _ ≤ ∏ p ∈ n.primeFactors, ((if p < N then B else 1) * ((p : ℝ) ^ h) ^ n.factorization p) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) hfac
    _ = (∏ p ∈ n.primeFactors, (if p < N then B else 1)) * (n : ℝ) ^ h := by
        rw [Finset.prod_mul_distrib, hProdPowEq]
    _ ≤ B ^ N * (n : ℝ) ^ h := by gcongr

end ArithmeticResults
