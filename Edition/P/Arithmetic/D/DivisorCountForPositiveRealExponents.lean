/- Reading edition
Proves a divisor count bound for every positive real exponent by controlling prime power
contributions and counting primes whose εth powers are below two.
-/

module
public import P.Arithmetic.O.OrthogonalPairCountInFourDimensions
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.Pair

namespace DivisorCountBound3

theorem succ_le_scaled_prime_pow_rpow2 {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (k + 1 : ℝ) ≤ (1 + 2 / ε) * ((p : ℝ) ^ k) ^ ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hLogTwoLeLogP : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hL := Real.log_two_gt_d9
  have hPrimePowerLower : 1 + ε * k * Real.log 2 ≤ ((p : ℝ) ^ k) ^ ε := by
    rw [← Real.rpow_pow_comm hp0.le, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, Real.rpow_def_of_pos hp0]
    have := Real.add_one_le_exp (Real.log p * (ε * k))
    have hk : (0 : ℝ) ≤ ε * k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hLogTwoLeLogP hk]
  have h2 : (0 : ℝ) ≤ 2 / ε := by positivity
  have hLogTermNonneg : (0 : ℝ) ≤ ε * k * Real.log 2 := by
    have : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have : (0 : ℝ) < Real.log 2 := by linarith
    positivity
  calc (k + 1 : ℝ) ≤ 1 + 2 / ε * (ε * k * Real.log 2) + ε * k * Real.log 2 + 2 / ε := by
        have : 2 / ε * (ε * k * Real.log 2) = 2 * k * Real.log 2 := by field_simp
        rw [this]
        have : (0 : ℝ) ≤ (k : ℝ) := by positivity
        nlinarith
    _ = (1 + 2 / ε) * (1 + ε * k * Real.log 2) := by ring
    _ ≤ (1 + 2 / ε) * ((p : ℝ) ^ k) ^ ε := by gcongr

theorem succ_le_pow_rpow_of_two_le {ε : ℝ} {p : ℕ} (h : 2 ≤ (p : ℝ) ^ ε) (k : ℕ) :
    (k + 1 : ℝ) ≤ ((p : ℝ) ^ k) ^ ε := by
  rw [← Real.rpow_pow_comm (Nat.cast_nonneg p)]
  calc (k + 1 : ℝ) = 1 + k * 1 := by ring
    _ ≤ (1 + 1) ^ k := one_add_mul_le_pow (by norm_num) k
    _ = 2 ^ k := by norm_num
    _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) h k

theorem le_two_rpow_inv_of_rpow_lt_two {ε : ℝ} (hε : 0 < ε) {p : ℕ} (h : (p : ℝ) ^ ε < 2) : (p : ℝ) ≤ (2 : ℝ) ^ (1 / ε) := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  calc (p : ℝ) = ((p : ℝ) ^ ε) ^ ε⁻¹ := (Real.rpow_rpow_inv hp hε.ne').symm
    _ ≤ (2 : ℝ) ^ (1 / ε) := by
      rw [one_div]
      exact Real.rpow_le_rpow (by positivity) h.le (by positivity)

theorem card_primes_rpow_lt_two_le {ε : ℝ} (hε : 0 < ε) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ((s.filter fun p : ℕ => (p : ℝ) ^ ε < 2).card : ℝ) ≤ (2 : ℝ) ^ (1 / ε) := by
  have hsub : (s.filter fun p : ℕ => (p : ℝ) ^ ε < 2) ⊆ Finset.Icc 1 ⌊(2 : ℝ) ^ (1 / ε)⌋₊ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_Icc]
    exact ⟨(hs p hp.1).one_lt.le, Nat.le_floor (le_two_rpow_inv_of_rpow_lt_two hε hp.2)⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  calc ((s.filter fun p : ℕ => (p : ℝ) ^ ε < 2).card : ℝ) ≤ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ (2 : ℝ) ^ (1 / ε) := Nat.floor_le (by positivity)

end DivisorCountBound3

open DivisorCountBound3 in
theorem divisor_count_power_bound2 : DivisorCountBound3 := by
  intro ε hε N hN
  have hNNeZero : N ≠ 0 := hN.ne'
  set C : ℝ := 1 + 2 / ε with hC
  have hOneLeC : 1 ≤ C := by
    have : 0 ≤ 2 / ε := by positivity
    linarith
  set s := N.primeFactors
  set c : ℕ → ℝ := fun p => if (p : ℝ) ^ ε < 2 then C else 1 with hc
  have hfac : ∀ p ∈ s, ((N.factorization p + 1 : ℕ) : ℝ) ≤ c p * ((p : ℝ) ^ N.factorization p) ^ ε := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    push_cast
    simp only [hc]
    split_ifs with h
    · exact succ_le_scaled_prime_pow_rpow2 hε hpp _
    · rw [one_mul]; exact succ_le_pow_rpow_of_two_le (not_lt.mp h) _
  have hRpowFactorization : (N : ℝ) ^ ε = ∏ p ∈ s, ((p : ℝ) ^ N.factorization p) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    congr 1
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hNNeZero]
    push_cast
    rfl
  have hProdCEq : ∏ p ∈ s, c p = C ^ (s.filter fun p : ℕ => (p : ℝ) ^ ε < 2).card := by
    simp only [hc]
    rw [Finset.prod_ite]
    simp
  calc (N.divisors.card : ℝ) = ∏ p ∈ s, ((N.factorization p + 1 : ℕ) : ℝ) := by
        rw [Nat.card_divisors hNNeZero]; push_cast; rfl
    _ ≤ ∏ p ∈ s, (c p * ((p : ℝ) ^ N.factorization p) ^ ε) := by
        gcongr with p hp
        exact hfac p hp
    _ = (∏ p ∈ s, c p) * (N : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hRpowFactorization]
    _ ≤ divisorBoundConstant ε * (N : ℝ) ^ ε := by
        gcongr
        rw [hProdCEq, divisorBoundConstant, ← hC, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hOneLeC
          (card_primes_rpow_lt_two_le hε s (fun p hp => Nat.prime_of_mem_primeFactors hp))

end ArithmeticCore.IntegralPointCounting2.Pair
