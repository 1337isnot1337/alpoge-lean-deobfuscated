/- Reading edition
Uses an elementary inequality bounding F by c⁻⁴ to show that a radical lower bound with
exponent 3/4 leaves only finitely many powerful terms in the relevant sequence.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private lemma le_inv_pow_four_of_radical_lower {c F r : ℝ} (hc : 0 < c) (hF : 0 < F)
    (hLow4 : c * F ^ (1 - (1 / 4) : ℝ) ≤ r) (hInd2 : r ^ 2 ≤ F) : F ≤ c⁻¹ ^ 4 := by
  set x : ℝ := F ^ (1 / 4 : ℝ) with hxDef
  have hx : 0 < x := Real.rpow_pos_of_pos hF _
  have hxBound : x ^ 4 = F := by
    rw [hxDef, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  have hx3 : F ^ (1 - (1 / 4) : ℝ) = x ^ 3 := by
    rw [hxDef, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  rw [hx3] at hLow4
  have hsq : (c * x ^ 3) ^ 2 ≤ x ^ 4 :=
    (pow_le_pow_left₀ (by positivity) hLow4 2).trans (hxBound ▸ hInd2)
  have hSqrtNonneg : (c * x) ^ 2 * x ^ 4 ≤ 1 * x ^ 4 := by
    linarith [show (c * x ^ 3) ^ 2 = (c * x) ^ 2 * x ^ 4 by ring]
  have hcx : c * x ≤ 1 := by nlinarith [le_of_mul_le_mul_right hSqrtNonneg (pow_pos hx 4), mul_pos hc hx]
  have hxc : x ≤ c⁻¹ := by rw [← one_div, le_div_iff₀ hc]; linarith
  rw [← hxBound]
  exact pow_le_pow_left₀ hx.le hxc 4

theorem powerful_fib_finite_of_radical_lower : PowerfulFibFiniteOfRadicalLower := by
  intro hDistBound hMemRadical
  obtain ⟨c, hc, hb⟩ := hMemRadical (1 / 4) (by norm_num)
  refine (Set.finite_Iic (⌈c⁻¹ ^ 4⌉₊ + 1)).subset fun n hn => ?_
  have hpos : 0 < Nat.fib n := hn.1
  have hn1 : 1 ≤ n := Nat.fib_pos.mp hpos
  have hInd2 : abcRadical (Nat.fib n) ^ 2 ≤ Nat.fib n := hDistBound 2 _ hn
  have hle := le_inv_pow_four_of_radical_lower hc (by exact_mod_cast hpos) (hb n hn1)
    (by exact_mod_cast hInd2)
  have hceil : Nat.fib n ≤ ⌈c⁻¹ ^ 4⌉₊ := by exact_mod_cast hle.trans (Nat.le_ceil _)
  have := Nat.le_fib_add_one n
  simp only [Set.mem_Iic]
  omega

end ArithmeticResults
