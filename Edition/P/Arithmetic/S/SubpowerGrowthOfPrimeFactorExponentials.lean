/- Reading edition
Separates small and large prime factors to bound r^ω(n) by a constant times n^ε for every
positive ε and positive integer n.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2

namespace PrimeFactorExponentialBound

theorem le_small_factor_mul_rpow (r : ℕ) {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) :
    (r : ℝ) ≤ (if (p : ℝ) < (r : ℝ) ^ ε⁻¹ then max (r : ℝ) 1 else 1) * (p : ℝ) ^ ε := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hp) hε.le
  split_ifs with h
  · calc (r : ℝ) ≤ max (r : ℝ) 1 := le_max_left _ _
      _ = max (r : ℝ) 1 * 1 := (mul_one _).symm
      _ ≤ max (r : ℝ) 1 * (p : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hp1 (le_trans zero_le_one (le_max_right _ _))
  · rw [one_mul]
    calc (r : ℝ) = ((r : ℝ) ^ ε⁻¹) ^ ε := (Real.rpow_inv_rpow (Nat.cast_nonneg r) hε.ne').symm
      _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg r) _) (not_lt.1 h) hε.le

end PrimeFactorExponentialBound

open PrimeFactorExponentialBound in
theorem prime_factor_exponential_bound : PrimeFactorExponentialBound := by
  intro r ε hε
  set T : ℝ := (r : ℝ) ^ ε⁻¹ with hT
  set M : ℝ := max (r : ℝ) 1 with hM
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  refine ⟨M ^ ⌈T⌉₊, fun n hn => ?_⟩
  set s := n.primeFactors with hs
  have hpos : ∀ p ∈ s, 1 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hProdBound : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hProdRpowLe : ∏ p ∈ s, (p : ℝ) ^ ε ≤ (n : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow s _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hProdBound hε.le
  have hcard : (s.filter (fun p : ℕ => (p : ℝ) < T)).card ≤ ⌈T⌉₊ := by
    calc (s.filter (fun p : ℕ => (p : ℝ) < T)).card ≤ (Finset.range ⌈T⌉₊).card := by
          refine Finset.card_le_card fun p hp => ?_
          rw [Finset.mem_filter] at hp
          exact Finset.mem_range.2 (Nat.lt_ceil.2 hp.2)
      _ = ⌈T⌉₊ := Finset.card_range _
  have hfac : ∏ p ∈ s, (if (p : ℝ) < T then M else 1) ≤ M ^ ⌈T⌉₊ := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    exact pow_le_pow_right₀ hM1 hcard
  calc (r : ℝ) ^ s.card = ∏ p ∈ s, (r : ℝ) := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ s, ((if (p : ℝ) < T then M else 1) * (p : ℝ) ^ ε) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg r)
          (fun p hp => le_small_factor_mul_rpow r hε (hpos p hp))
    _ = (∏ p ∈ s, (if (p : ℝ) < T then M else 1)) * ∏ p ∈ s, (p : ℝ) ^ ε :=
        Finset.prod_mul_distrib
    _ ≤ M ^ ⌈T⌉₊ * (n : ℝ) ^ ε :=
        mul_le_mul hfac hProdRpowLe (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
          (pow_nonneg (le_trans zero_le_one hM1) _)

end ArithmeticCore.PolynomialValues2
