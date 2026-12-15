/- Reading edition
P.M01998 · Why are only finitely many Fibonacci numbers powerful?

A positive integer is powerful if p² divides it for every prime p dividing it. The theorem
has two hypotheses. KFullRadicalPowerBound, proved in P.M02301, gives rad(F)² ≤ F for
powerful F. FibonacciRadicalLowerBound, derived from abc through P.M79643 and P.M24302,
gives for every δ > 0 some c > 0 with c · Fₙ^(1 − δ) ≤ rad Fₙ for all n ≥ 1.

Line 30 of the source takes δ = 1/4. Let Fₙ be powerful, F = Fₙ and x = F^(1/4). The lower
bound is c · x³ ≤ rad F, and the upper bound is rad(F)² ≤ x⁴ (lines 12–20). Together they
give c² · x⁶ ≤ x⁴, hence c · x ≤ 1 and F ≤ c⁻⁴ (lines 21–26). The two bounds conflict for
large F because the exponent 3/4 exceeds 1/2.

It remains to pass from F to n. Since n ≤ Fₙ + 1 (line 38), every such index is at most
⌈c⁻⁴⌉ + 1, and the set of indices lies in a finite interval (line 31). Powerful numbers are
positive by definition, so n = 0 is not in the set, and n ≥ 1 as the lower bound requires
(lines 32–33).
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private lemma le_inv_pow_four_of_radical_lower {c F r : ℝ} (hc : 0 < c) (hF : 0 < F)
    (hLowerRad : c * F ^ (1 - (1 / 4) : ℝ) ≤ r) (hSqLe27 : r ^ 2 ≤ F) : F ≤ c⁻¹ ^ 4 := by
  set x : ℝ := F ^ (1 / 4 : ℝ) with hxDef
  have hx : 0 < x := Real.rpow_pos_of_pos hF _
  have hxPow : x ^ 4 = F := by
    rw [hxDef, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  have hx3 : F ^ (1 - (1 / 4) : ℝ) = x ^ 3 := by
    rw [hxDef, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  rw [hx3] at hLowerRad
  have hsq : (c * x ^ 3) ^ 2 ≤ x ^ 4 :=
    (pow_le_pow_left₀ (by positivity) hLowerRad 2).trans (hxPow ▸ hSqLe27)
  have hSqLe : (c * x) ^ 2 * x ^ 4 ≤ 1 * x ^ 4 := by
    linarith [show (c * x ^ 3) ^ 2 = (c * x) ^ 2 * x ^ 4 by ring]
  have hcx : c * x ≤ 1 := by nlinarith [le_of_mul_le_mul_right hSqLe (pow_pos hx 4), mul_pos hc hx]
  have hxc : x ≤ c⁻¹ := by rw [← one_div, le_div_iff₀ hc]; linarith
  rw [← hxPow]
  exact pow_le_pow_left₀ hx.le hxc 4

theorem powerful_fib_finite_of_radical_lower : PowerfulFibFiniteOfRadicalLower := by
  intro hBase hMemRadical
  obtain ⟨c, hc, hb⟩ := hMemRadical (1 / 4) (by norm_num)
  refine (Set.finite_Iic (⌈c⁻¹ ^ 4⌉₊ + 1)).subset fun n hn => ?_
  have hpos : 0 < Nat.fib n := hn.1
  have hn1 : 1 ≤ n := Nat.fib_pos.mp hpos
  have hSqLe27 : abcRadical (Nat.fib n) ^ 2 ≤ Nat.fib n := hBase 2 _ hn
  have hle := le_inv_pow_four_of_radical_lower hc (by exact_mod_cast hpos) (hb n hn1)
    (by exact_mod_cast hSqLe27)
  have hceil : Nat.fib n ≤ ⌈c⁻¹ ^ 4⌉₊ := by exact_mod_cast hle.trans (Nat.le_ceil _)
  have := Nat.le_fib_add_one n
  simp only [Set.mem_Iic]
  omega

end ArithmeticResults
