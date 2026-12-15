/- Reading edition
Shows a powerful value aⁿ + b with large radical forces aⁿ below an explicit bound, so
only finitely many such exponents n exist under a radical lower bound.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

private theorem pow_le_of_powerful_shift_radical_lower (hDistBound : KFullRadicalPowerBound) {a : ℕ} (ha : 2 ≤ a)
    {b : ℤ} {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : IsPowerful2 ((a : ℤ) ^ n + b).natAbs)
    (hMemRadical : c * (a : ℝ) ^ ((n : ℝ) * (1 - 1 / 4)) ≤ integerRadical ((a : ℤ) ^ n + b)) :
    (a : ℝ) ^ n ≤ ((1 + |(b : ℝ)|) / c ^ 2) ^ 2 := by
  set t : ℝ := (a : ℝ) ^ ((n : ℝ) / 4) with ht
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have htLower : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ a)) (by positivity)
  have hPowBound8 (k : ℕ) : t ^ k = (a : ℝ) ^ ((n : ℝ) / 4 * k) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul ha0]
  have h4 : (a : ℝ) ^ n = t ^ 4 := by
    rw [hPowBound8, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h3 : c * t ^ 3 ≤ integerRadical ((a : ℤ) ^ n + b) := by
    convert hMemRadical using 3
    rw [hPowBound8]
    congr 1
    push_cast
    ring
  have hsq : (integerRadical ((a : ℤ) ^ n + b) : ℝ) ^ 2 ≤ t ^ 4 * (1 + |(b : ℝ)|) := by
    have hle : (integerRadical ((a : ℤ) ^ n + b) : ℝ) ^ 2 ≤ (((a : ℤ) ^ n + b).natAbs : ℝ) := by
      exact_mod_cast hDistBound 2 _ hn
    rw [Nat.cast_natAbs, Int.cast_abs] at hle
    push_cast at hle
    have hb := abs_add_le ((a : ℝ) ^ n) (b : ℝ)
    rw [abs_of_nonneg (pow_nonneg ha0 n), h4] at hb
    rw [h4] at hle
    nlinarith [abs_nonneg (b : ℝ), one_le_pow₀ (n := 4) htLower]
  have hFourLe4 : 0 < t ^ 4 := by positivity
  have hct : c ^ 2 * t ^ 2 ≤ 1 + |(b : ℝ)| := by
    have h6 : (c * t ^ 3) ^ 2 ≤ t ^ 4 * (1 + |(b : ℝ)|) :=
      (pow_le_pow_left₀ (by positivity) h3 2).trans hsq
    have : t ^ 4 * (c ^ 2 * t ^ 2) ≤ t ^ 4 * (1 + |(b : ℝ)|) := by nlinarith
    exact le_of_mul_le_mul_left this hFourLe4
  have hSq : t ^ 2 ≤ (1 + |(b : ℝ)|) / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [h4, show t ^ 4 = (t ^ 2) ^ 2 by ring]
  exact pow_le_pow_left₀ (by positivity) hSq 2

theorem powerful_power_finite_of_radical_lower : PowerfulPowerFiniteOfRadicalLower := by
  intro hDistBound hMemRadical a ha b hb
  obtain ⟨c, hc, hbound⟩ := hMemRadical a ha b hb (1 / 4) (by norm_num)
  refine (Set.finite_Iic ⌈((1 + |(b : ℝ)|) / c ^ 2) ^ 2⌉₊).subset fun n hn => ?_
  have hNonzero : (a : ℤ) ^ n + b ≠ 0 := Int.natAbs_pos.mp hn.1
  have hle := pow_le_of_powerful_shift_radical_lower hDistBound ha hc hn (hbound n hNonzero)
  have hlt : (n : ℝ) < (a : ℝ) ^ n :=
    calc (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      _ ≤ (a : ℝ) ^ n := pow_le_pow_left₀ zero_le_two (by exact_mod_cast ha) n
  exact Nat.cast_le.mp ((hlt.trans_le hle).le.trans (Nat.le_ceil _))

end ArithmeticResults
