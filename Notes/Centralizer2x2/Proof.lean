import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Matrices commuting with a non-scalar 2×2 matrix

To write M as a • 1 + b • A, we read off b from a nonzero off-diagonal entry of A.
If A is diagonal, we use the difference of its diagonal entries instead.
In all three cases the top left entry then determines a.
-/

namespace Centralizer2x2

variable {F : Type*} [Field F] {A M : Matrix (Fin 2) (Fin 2) F}

-- Project 04 · P.M13680 · lines 16–21 · adapted
-- Expand one entry of MA = AM so each case can use just the equations it needs.
theorem commute_entry (h : Commute M A) (i j : Fin 2) :
    M i 0 * A 0 j + M i 1 * A 1 j = A i 0 * M 0 j + A i 1 * M 1 j := by
  have e : (M * A) i j = (A * M) i j := by rw [h.eq]
  simpa only [Matrix.mul_apply, Fin.sum_univ_two] using e

-- Project 04 · P.M13680 · lines 49–56 · adapted
/-- The top right entry gives b = M 0 1 / A 0 1. -/
theorem eq_add_smul_of_upper_ne_zero (h : Commute M A) (h01 : A 0 1 ≠ 0) :
    ∃ a b : F, M = a • 1 + b • A := by
  refine ⟨M 0 0 - M 0 1 / A 0 1 * A 0 0, M 0 1 / A 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · field_simp
  · field_simp
    linear_combination -commute_entry h 0 0
  · field_simp
    linear_combination -commute_entry h 0 1

-- Project 04 · P.M13680 · lines 41–48 · adapted
/-- When only the lower off-diagonal entry is nonzero, it determines b. -/
theorem eq_add_smul_of_lower_ne_zero (h : Commute M A) (h01 : A 0 1 = 0) (h10 : A 1 0 ≠ 0) :
    ∃ a b : F, M = a • 1 + b • A := by
  -- The bottom right equation forces M to be lower triangular too.
  have m01 : M 0 1 = 0 := by
    have hz : M 0 1 * A 1 0 = 0 := by
      linear_combination -commute_entry h 1 1 + M 1 0 * h01
    exact (mul_eq_zero.mp hz).resolve_right h10
  refine ⟨M 0 0 - M 1 0 / A 1 0 * A 0 0, M 1 0 / A 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, m01]
  · field_simp
  · field_simp
    linear_combination commute_entry h 1 0

-- Project 04 · P.M13680 · lines 22–40 · adapted
/-- A non-scalar diagonal matrix has distinct diagonal entries, so M is diagonal too. -/
theorem eq_add_smul_of_diagonal (hA : ∀ s : F, A ≠ s • 1) (h : Commute M A)
    (h01 : A 0 1 = 0) (h10 : A 1 0 = 0) :
    ∃ a b : F, M = a • 1 + b • A := by
  have hdiff : A 0 0 - A 1 1 ≠ 0 := by
    intro he
    refine hA (A 0 0) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, sub_eq_zero.mp he]
  have m01 : M 0 1 = 0 := by
    have hz : M 0 1 * (A 0 0 - A 1 1) = 0 := by
      linear_combination -commute_entry h 0 1 + M 0 0 * h01 - M 1 1 * h01
    exact (mul_eq_zero.mp hz).resolve_right hdiff
  have m10 : M 1 0 = 0 := by
    have hz : M 1 0 * (A 0 0 - A 1 1) = 0 := by
      linear_combination commute_entry h 1 0 - M 1 1 * h10 + M 0 0 * h10
    exact (mul_eq_zero.mp hz).resolve_right hdiff
  -- Subtracting the two diagonal equations eliminates a.
  let b := (M 0 0 - M 1 1) / (A 0 0 - A 1 1)
  refine ⟨M 0 0 - b * A 0 0, b, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10, m01, m10, b]
  field_simp
  ring

-- Project 04 · P.M13680 · lines 13–56 · adapted
-- Split the proof of Matrix.w807242 into the three cases above.
theorem eq_add_smul_of_commute_not_scalar (hA : ∀ s : F, A ≠ s • 1) (h : Commute M A) :
    ∃ a b : F, M = a • 1 + b • A := by
  by_cases h01 : A 0 1 = 0
  · by_cases h10 : A 1 0 = 0
    · exact eq_add_smul_of_diagonal hA h h01 h10
    · exact eq_add_smul_of_lower_ne_zero h h01 h10
  · exact eq_add_smul_of_upper_ne_zero h h01

end Centralizer2x2
