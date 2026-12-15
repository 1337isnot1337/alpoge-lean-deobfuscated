/- Reading edition
P.M20522 · How many consecutive radicals determine a positive integer?

The hypothesis is the bound of P.M75139 with some K: if 0 < x < y and rad(x + i) = rad(y + i)
for i = 0, 1, 2, then y ≤ K². The conclusion gives one k for all positive integers x and y. If
rad(x + i) = rad(y + i) for every i ≤ k, then x = y.

Let T be K² rounded up and take k = T + 2 (source line 23). Suppose x < y and the radicals agree
for all i ≤ T + 2. The hypothesis can be applied at the end of this run, to x + T and y + T
(lines 13–15). It gives y + T ≤ K² ≤ T, which is impossible because y > 0 (lines 16–19). If
y < x, exchange x and y (line 27).
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem false_of_long_radical_agreement {K : ℝ} (hK : MatchingRadicalTripleBoundAt K) {x y : ℕ}
    (hx : 0 < x) (hxy : x < y) (h : ∀ i ≤ ⌈K ^ 2⌉₊ + 2, abcRadical (x + i) = abcRadical (y + i)) :
    False := by
  have hy := hK (x + ⌈K ^ 2⌉₊) (y + ⌈K ^ 2⌉₊) (by omega) (by omega) fun i hi => by
    rw [add_assoc, add_assoc]
    exact h _ (by omega)
  have hceil := Nat.le_ceil (K ^ 2)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hx.trans hxy
  push_cast at hy
  linarith

theorem radical_agreement_run_bounded : RadicalBlockUniquenessOfTripleBound := by
  rintro ⟨K, hK⟩
  refine ⟨⌈K ^ 2⌉₊ + 2, fun x y hx hy h => ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact (false_of_long_radical_agreement hK hx hlt h).elim
  · rfl
  · exact (false_of_long_radical_agreement hK hy hgt fun i hi => (h i hi).symm).elim

end ArithmeticResults
