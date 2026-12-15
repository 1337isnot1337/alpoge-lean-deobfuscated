/- Reading edition
P.M96726 · Why does 1/p + 1/q + 1/r < 1 imply 1/p + 1/q + 1/r ≤ 41/42?

Two reciprocals with sum below 1 have sum at most 5/6. An entry 1 is impossible, two entries
2 give exactly 1, and otherwise the sum is at most 1/2 + 1/3 (source lines 12–38).

If one of the three exponents is at least 7, its reciprocal is at most 1/7. The other two
have sum below 1, so the total is at most 5/6 + 1/7 = 41/42 (lines 47–52). The exponents
2, 3, 7 attain this value. If all three are at most 6, Lean checks the 216 triples
(line 53). The largest sum below 1 among them is 1/2 + 1/4 + 1/5 = 19/20.

P.M67388 needs a bound below 1 that is the same for all exponents, so that one value of ε
in the abc inequality serves every triple.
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
  have hqInvPos : (0 : ℚ) < 1 / q := by positivity
  obtain hp1 | hp2 := lt_or_ge p 2
  · obtain rfl : p = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  obtain hQLt | hqGeTwo := lt_or_ge q 2
  · obtain rfl : q = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  have hp' : (1 : ℚ) / p ≤ 1 / 2 := by
    simpa using one_div_nat_antitone (m := 2) (by norm_num) hp2
  have hq' : (1 : ℚ) / q ≤ 1 / 2 := by
    simpa using one_div_nat_antitone (m := 2) (by norm_num) hqGeTwo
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
  have hqInvPos : (0 : ℚ) < 1 / q := by positivity
  have hr0 : (0 : ℚ) < 1 / r := by positivity
  have hInvLe {n : ℕ} (hn : 7 ≤ n) : (1 : ℚ) / n ≤ 1 / 7 := by
    simpa using one_div_nat_antitone (m := 7) (by norm_num) hn
  obtain hSevenCmp | hSevenCmp := le_or_gt 7 r
  · linarith [reciprocal_pair_le_five_sixths hp hq (by linarith), hInvLe hSevenCmp]
  obtain hQCase | hQCase := le_or_gt 7 q
  · linarith [reciprocal_pair_le_five_sixths hp hr (by linarith), hInvLe hQCase]
  obtain hPCase | hPCase := le_or_gt 7 p
  · linarith [reciprocal_pair_le_five_sixths hq hr (by linarith), hInvLe hPCase]
  interval_cases p <;> interval_cases q <;> interval_cases r <;> revert h <;> norm_num

end ArithmeticResults
