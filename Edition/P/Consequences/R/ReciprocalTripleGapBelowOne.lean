/- Reading edition
Uses monotonicity of reciprocals and a two-term bound of 5/6 to show that three positive
integer reciprocals summing to less than one sum to at most 41/42.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

private theorem one_div_nat_antitone {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (1 : ℚ) / n ≤ 1 / m :=
  one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast hmn)

private theorem reciprocal_pair_le_five_sixths {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (1 : ℚ) / p + 1 / q < 1) : (1 : ℚ) / p + 1 / q ≤ 5 / 6 := by
  have hp0 : (0 : ℚ) < 1 / p := by positivity
  have hqPos2 : (0 : ℚ) < 1 / q := by positivity
  obtain hp1 | hp2 := lt_or_ge p 2
  · obtain rfl : p = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  obtain hqLower | hTwoLe7 := lt_or_ge q 2
  · obtain rfl : q = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  have hp' : (1 : ℚ) / p ≤ 1 / 2 := by
    simpa using one_div_nat_antitone (m := 2) (by norm_num) hp2
  have hq' : (1 : ℚ) / q ≤ 1 / 2 := by
    simpa using one_div_nat_antitone (m := 2) (by norm_num) hTwoLe7
  obtain hp3 | hp3 := le_or_gt 3 p
  · have : (1 : ℚ) / p ≤ 1 / 3 := by
      simpa using one_div_nat_antitone (m := 3) (by norm_num) hp3
    linarith
  obtain hq3 | hq3 := le_or_gt 3 q
  · have : (1 : ℚ) / q ≤ 1 / 3 := by
      simpa using one_div_nat_antitone (m := 3) (by norm_num) hq3
    linarith
  obtain rfl : p = 2 := by omega
  obtain rfl : q = 2 := by omega
  norm_num at h

theorem reciprocal_triple_gap : ReciprocalTripleGap := by
  intro p q r hp hq hr h
  have hp0 : (0 : ℚ) < 1 / p := by positivity
  have hqPos2 : (0 : ℚ) < 1 / q := by positivity
  have hr0 : (0 : ℚ) < 1 / r := by positivity
  have hSevenLe {n : ℕ} (hn : 7 ≤ n) : (1 : ℚ) / n ≤ 1 / 7 := by
    simpa using one_div_nat_antitone (m := 7) (by norm_num) hn
  obtain hSevenCmp | hSevenCmp := le_or_gt 7 r
  · linarith [reciprocal_pair_le_five_sixths hp hq (by linarith), hSevenLe hSevenCmp]
  obtain hInvBound5 | hInvBound5 := le_or_gt 7 q
  · linarith [reciprocal_pair_le_five_sixths hp hr (by linarith), hSevenLe hInvBound5]
  obtain hSeventh | hSeventh := le_or_gt 7 p
  · linarith [reciprocal_pair_le_five_sixths hq hr (by linarith), hSevenLe hSeventh]
  interval_cases p <;> interval_cases q <;> interval_cases r <;> revert h <;> norm_num

end ArithmeticResults
