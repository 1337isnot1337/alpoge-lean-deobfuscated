import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Split one term without introducing a zero pair

The height argument replaces a missing fourth term by splitting a
nonzero term `t` in the relation `t + u + v = 0` into `2*t` and `-t`.
Choose `t` distinct from both other terms. The three pairs containing
`2*t` then have sums `t`, `t-v` and `t-u`, all nonzero.

Each other unordered pair is the complement of one of those three.
Since the four-term sum is zero, complementary pair sums are opposite.
There is no need to test the twelve ordered pairs by separate algebra.

Source: project-12 P.M08018 lines 122–136. The predicate is the two-line
definition in P.M68112 lines 21–22, isolated here so the finite
construction can be checked without importing the height argument.
-/

open scoped BigOperators

namespace FourTermTeaching

-- Project 12 · P.M68112 · lines 21–22 (supporting definition)
def NondegenerateFourTermSum {R : Type} [AddCommGroup R] (s : Fin 4 → R) : Prop :=
  ∑ i, s i = 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i + s j ≠ 0

-- Project 12 · P.M08018 · lines 128–136 · adapted
/-- In a four-term zero sum, nonzero pairs meeting the first term force
the three complementary pairs to be nonzero. -/
private theorem nonzeroPairsOfFirstTerm {R : Type} [AddCommGroup R] {a b c d : R}
    (sumZero : a + b + c + d = 0)
    (ab : a + b ≠ 0) (ac : a + c ≠ 0) (ad : a + d ≠ 0) :
    ∀ i j : Fin 4, i ≠ j → ![a, b, c, d] i + ![a, b, c, d] j ≠ 0 := by
  have nonzeroComplement {x y : R} (pairPartition : x + y = 0) (xNonzero : x ≠ 0) :
      y ≠ 0 := by
    intro yZero
    exact xNonzero (by simpa [yZero] using pairPartition)
  have cd : c + d ≠ 0 :=
    nonzeroComplement (by simpa only [add_assoc] using sumZero) ab
  have bd : b + d ≠ 0 :=
    nonzeroComplement (by simpa only [add_assoc, add_comm, add_left_comm] using sumZero) ac
  have bc : b + c ≠ 0 :=
    nonzeroComplement (by simpa only [add_assoc, add_comm, add_left_comm] using sumZero) ad
  have orderedPairs (i j : Fin 4) (ordered : i < j) : ![a, b, c, d] i + ![a, b, c, d] j ≠ 0 := by
    fin_cases i <;> fin_cases j <;> simp at ordered ⊢
    · exact ab
    · exact ac
    · exact ad
    · exact bc
    · exact bd
    · exact cd
  intro i j distinct
  rcases lt_or_gt_of_ne distinct with iBeforeJ | jBeforeI
  · exact orderedPairs i j iBeforeJ
  · rw [add_comm]
    exact orderedPairs j i jBeforeI

-- Project 12 · P.M08018 · lines 122–136 · adapted
/-- The nondegenerate four-term relation used at the downstream height reduction. -/
theorem splitOneTermIntoTwo {F : Type} [Field F] [CharZero F] (t u v : F)
    (tNonzero : t ≠ 0) (uNonzero : u ≠ 0) (vNonzero : v ≠ 0)
    (sumZero : t + u + v = 0) (tDifferentU : t ≠ u) (tDifferentV : t ≠ v) :
    NondegenerateFourTermSum ![2 * t, -t, u, v] := by
  have splitSumZero : 2 * t + -t + u + v = 0 := by
    linear_combination sumZero
  have firstPair : 2 * t + -t ≠ 0 := by
    simpa [two_mul, add_assoc] using tNonzero
  have firstWithU : 2 * t + u ≠ 0 := by
    have pairSum : 2 * t + u = t - v := by
      linear_combination sumZero
    rw [pairSum]
    exact sub_ne_zero.mpr tDifferentV
  have firstWithV : 2 * t + v ≠ 0 := by
    have pairSum : 2 * t + v = t - u := by
      linear_combination sumZero
    rw [pairSum]
    exact sub_ne_zero.mpr tDifferentU
  refine ⟨?_, ?_, nonzeroPairsOfFirstTerm splitSumZero firstPair firstWithU firstWithV⟩
  · simpa [Fin.sum_univ_four] using splitSumZero
  · intro j
    fin_cases j <;> simp [tNonzero, uNonzero, vNonzero]

end FourTermTeaching
