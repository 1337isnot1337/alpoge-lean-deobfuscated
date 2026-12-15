/- Reading edition
Shows that for p ≥ 10⁴⁰, one third of the floored fourth root exceeds one quarter of the
fourth root by at least 10⁸.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements

@[expose] public section

namespace ArithmeticResults.DegreeTheory


theorem fourth_root_quarter_le_floor_margin {p : ℕ} (hp : 10 ^ 40 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 4 ≤ (⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - 10 ^ 8 := by
  set x : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) with hx
  have hFourthRoot : (10 : ℝ) ^ 10 = ((10 : ℝ) ^ 40) ^ (1 / 4 : ℝ) := by
    rw [show (10 : ℝ) ^ 40 = ((10 : ℝ) ^ 10) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hTenPowLeX : (10 : ℝ) ^ 10 ≤ x := by
    rw [hFourthRoot, hx]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp) (by norm_num)
  have hfl : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  norm_num at hTenPowLeX ⊢
  linarith

end ArithmeticResults.DegreeTheory
