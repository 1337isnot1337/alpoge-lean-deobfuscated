/- Reading edition
Combines the Fibonacci–Lucas square identity with a radical estimate for 5(2LF)² and the
integer abc hypothesis to derive the stated Fibonacci bound.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private lemma two_mul_fib_add_two_sub_fib_succ (m : ℕ) :
    2 * (Nat.fib (m + 2) : ℤ) - Nat.fib (m + 1) = ((Nat.fib (m + 1) + 2 * Nat.fib m : ℕ) : ℤ) := by
  rw [Nat.fib_add_two]
  push_cast
  ring

private lemma radical_lucas_fib_product_sq_le (hMemRadical : NaturalRadicalProperties) {L F : ℕ} (hL : 0 < L) :
    abcRadical ((L * F * 2) ^ 2 * 5) ≤ 10 * L * abcRadical F := by
  obtain ⟨hmul, hPowBound8, hle, -⟩ := hMemRadical
  calc abcRadical ((L * F * 2) ^ 2 * 5) ≤ abcRadical ((L * F * 2) ^ 2) * abcRadical 5 := hmul _ _
    _ = abcRadical (L * F * 2) * abcRadical 5 := by rw [hPowBound8 _ 2 two_pos]
    _ ≤ abcRadical L * abcRadical F * abcRadical 2 * abcRadical 5 := by
        gcongr
        exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))
    _ ≤ L * abcRadical F * 2 * 5 := by
        gcongr
        exacts [hle L hL, hle 2 two_pos, hle 5 (by norm_num)]
    _ = 10 * L * abcRadical F := by ring

theorem fibonacci_bound_of_integer_abc : FibonacciBoundOfIntegerAbc := by
  intro hMemRadical hSuccStep2 ε K hε hK n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set F := Nat.fib (m + 1)
  set L := Nat.fib (m + 1) + 2 * Nat.fib m
  have hF : 0 < F := Nat.fib_pos.2 (Nat.succ_pos m)
  have hL : 0 < L := by omega
  have hCubeLower : L ≤ 3 * F := by
    have := Nat.fib_le_fib_succ (n := m)
    omega
  have auxiliaryBlockCompatibility : (L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2) + -(4 * (-1) ^ (m + 1)) = 0 := by
    have := hSuccStep2 (m + 1)
    rw [two_mul_fib_add_two_sub_fib_succ] at this
    linear_combination this
  have hb : -(5 * (F : ℤ) ^ 2) ≠ 0 := neg_ne_zero.2 (by positivity)
  have hc : -(4 * (-1 : ℤ) ^ (m + 1)) ≠ 0 := by simp
  have hbound := hK _ _ _ auxiliaryBlockCompatibility (by positivity) hb hc
  set g := Int.gcd ((L : ℤ) ^ 2) (-(5 * (F : ℤ) ^ 2))
  have hSign5 : (g : ℤ) ∣ -(4 * (-1) ^ (m + 1)) := by
    have : -(4 * (-1 : ℤ) ^ (m + 1)) = -((L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2)) := by linarith
    rw [this]
    exact (dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)).neg_right
  have hIterBound2 : g ≤ 4 := by
    have := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.2 hSign5)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  set q := (L : ℤ) ^ 2 / g * (-(5 * (F : ℤ) ^ 2) / g) * (-(4 * (-1) ^ (m + 1)) / g)
  have hrq : integerRadical q ≤ 30 * F * abcRadical F := by
    have hq : q ∣ (((L * F * 2) ^ 2 * 5 : ℕ) : ℤ) * (-1) ^ (m + 1) := by
      have ha : (g : ℤ) ∣ (L : ℤ) ^ 2 := Int.gcd_dvd_left _ _
      have hb' : (g : ℤ) ∣ -(5 * (F : ℤ) ^ 2) := Int.gcd_dvd_right _ _
      have h := mul_dvd_mul (mul_dvd_mul (Int.ediv_dvd_of_dvd ha) (Int.ediv_dvd_of_dvd hb'))
        (Int.ediv_dvd_of_dvd hSign5)
      convert h using 1
      push_cast
      ring
    have hqAux3 : q.natAbs ∣ (L * F * 2) ^ 2 * 5 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hq
    calc integerRadical q = abcRadical q.natAbs := rfl
      _ ≤ abcRadical ((L * F * 2) ^ 2 * 5) := hMemRadical.2.2.2 _ _ hqAux3 (by positivity)
      _ ≤ 10 * L * abcRadical F := radical_lucas_fib_product_sq_le hMemRadical hL
      _ ≤ 10 * (3 * F) * abcRadical F := by gcongr
      _ = 30 * F * abcRadical F := by ring
  have hmax : (((F : ℤ) ^ 2 : ℤ) : ℝ) ≤
      ((max |(L : ℤ) ^ 2| (max |-(5 * (F : ℤ) ^ 2)| |-(4 * (-1 : ℤ) ^ (m + 1))|) : ℤ) : ℝ) := by
    refine Int.cast_le.2 (le_max_of_le_right (le_max_of_le_left ?_))
    rw [abs_neg, abs_of_nonneg (by positivity)]
    nlinarith
  have hK0 : 0 ≤ K := by
    by_contra h
    have : K * g * (integerRadical q : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le
        (by positivity)) (by positivity)
    have : (0 : ℝ) < (((F : ℤ) ^ 2 : ℤ) : ℝ) := by positivity
    linarith
  calc (F : ℝ) ^ 2 = (((F : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ K * g * (integerRadical q : ℝ) ^ (1 + ε) := hmax.trans hbound
    _ ≤ K * 4 * ((30 * F * abcRadical F : ℕ) : ℝ) ^ (1 + ε) := by
        gcongr
        exact_mod_cast hIterBound2
    _ = 4 * K * (30 * (F : ℝ) * abcRadical F) ^ (1 + ε) := by push_cast; ring

end ArithmeticResults
