/- Reading edition
Uses a polynomial evaluation radical bound to rule out short descending factorials
divisible by b! whose prime factors are all at most b.
-/

module
public import P.Consequences.R.RadicalOfFallingFactorials
public import P.Consequences.R.RadicalOfSmoothNumbers
public import P.Consequences.B.BinaryFactorialValuationBounds
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace ArithmeticResults

open StatementData

def descendingFactorialThreshold (k : ℕ) : ℕ := max 100 (257 * k + 1)

private theorem twice_le_two_pow_add_two : ∀ k : ℕ, 2 * k ≤ 2 ^ k + 2
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := twice_le_two_pow_add_two (k + 1)
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    rw [e1] at ih
    rw [e2]
    linarith

private theorem twice_log_two_le_self_add_two (b : ℕ) : 2 * Nat.log 2 b ≤ b + 2 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have h1 := Nat.pow_log_le_self 2 hb
    have h2 := twice_le_two_pow_add_two (Nat.log 2 b)
    linarith

theorem descending_factorial_threshold_mono : Monotone descendingFactorialThreshold := by
  intro a b hab
  exact max_le_max le_rfl (by omega)

theorem descending_factorial_threshold_primrec : Primrec descendingFactorialThreshold := by
  unfold descendingFactorialThreshold
  exact Primrec.nat_max.comp (Primrec.const 100)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 257) Primrec.id) (Primrec.const 1))

theorem short_desc_factorial_contradiction {K : ℕ → ℕ → ℕ → ℕ} (hK : IntegerEvaluationRadicalBound K) (n m b : ℕ)
    (hn : descendingFactorialThreshold (K 100 (Nat.factorial 100) 1) ≤ n) (hm : 100 ≤ m) (hmn : 2 * m < n)
    (hLogLt6 : (m : ℝ) ≤ 10 * Real.logb 2 n) (hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b)
    (hdvd : b.factorial ∣ n.descFactorial m) : False := by
  set k := K 100 (Nat.factorial 100) 1
  have hHundredLeN2 : 100 ≤ n := le_trans (le_max_left _ _) hn
  have hNGe : 257 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hLinearLeN : (257 : ℝ) * k + 1 ≤ n := by exact_mod_cast hNGe
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmn' : m ≤ n := by omega
  have hD : n.descFactorial m ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hDescDvd : n.descFactorial 100 ∣ n.descFactorial m :=
    Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial hm)
  have hRadicalLe : abcRadical (n.descFactorial 100) ≤ abcRadical (n.descFactorial m) := by
    unfold abcRadical
    apply Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono hDescDvd hD)
    intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have h4 := radical_le_four_pow_of_smooth hp
  have hBoundAt100 := radical_descFactorial_lower_bound hK (j := 100) (by norm_num) n hHundredLeN2
  have hA : (n : ℝ) ^ ((100 : ℝ) - 3 / 2) ≤ (k : ℝ) * (4 : ℝ) ^ b := by
    have hRadicalLeReal : (abcRadical (n.descFactorial 100) : ℝ) ≤ (abcRadical (n.descFactorial m) : ℝ) := by
      exact_mod_cast hRadicalLe
    have hRadicalLePow : (abcRadical (n.descFactorial m) : ℝ) ≤ ((4 ^ b : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at hBoundAt100 hRadicalLePow
    calc (n : ℝ) ^ ((100 : ℝ) - 3 / 2) ≤ (k : ℝ) * (abcRadical (n.descFactorial 100) : ℝ) := hBoundAt100
      _ ≤ (k : ℝ) * (4 : ℝ) ^ b := mul_le_mul_of_nonneg_left (hRadicalLeReal.trans hRadicalLePow) hKNonneg
  have hv1 : padicValNat 2 b.factorial ≤ padicValNat 2 (n.descFactorial m) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← padicValNat_dvd_iff_le hD]
    exact pow_padicValNat_dvd.trans hdvd
  have hMonoAux := padic_val_two_desc_factorial_le hmn'
  have hPadicVal := le_padic_val_two_factorial_add_log b
  have hlb := twice_log_two_le_self_add_two b
  have hb : b ≤ 2 * m + 2 * Nat.log 2 n + 4 := by omega
  have hln : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    have := Real.natLog_le_logb n 2
    simpa using this
  have hBLe : (b : ℝ) ≤ Real.logb 2 n * 22 + 4 := by
    have : (b : ℝ) ≤ 2 * m + 2 * (Nat.log 2 n : ℝ) + 4 := by exact_mod_cast hb
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hTwoPowEight : (2 : ℝ) ^ (8 : ℝ) = 256 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hFourPowLe : (4 : ℝ) ^ b ≤ 256 * (n : ℝ) ^ (44 : ℝ) := by
    calc (4 : ℝ) ^ b = (2 : ℝ) ^ ((2 * b : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, pow_mul]
          norm_num
      _ ≤ (2 : ℝ) ^ (Real.logb 2 n * 44 + 8) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          linarith
      _ = 256 * (n : ℝ) ^ (44 : ℝ) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hnpos, hTwoPowEight]
          ring
  have hsplit : (n : ℝ) ^ ((100 : ℝ) - 3 / 2) = (n : ℝ) ^ (44 : ℝ) * (n : ℝ) ^ ((109 : ℝ) / 2) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have hNLePow : (n : ℝ) ≤ (n : ℝ) ^ ((109 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hPow44Pos : 0 < (n : ℝ) ^ (44 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hmid : (n : ℝ) ^ (44 : ℝ) * (n : ℝ) ^ ((109 : ℝ) / 2) ≤ (n : ℝ) ^ (44 : ℝ) * (256 * k) := by
    have h1 := hA.trans (mul_le_mul_of_nonneg_left hFourPowLe hKNonneg)
    rw [hsplit] at h1
    linarith
  have hLe := le_of_mul_le_mul_left hmid hPow44Pos
  linarith

end ArithmeticResults
