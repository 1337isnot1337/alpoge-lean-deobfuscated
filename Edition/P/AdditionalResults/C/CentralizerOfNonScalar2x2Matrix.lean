/- Reading edition
Proves that any 2×2 matrix commuting with a non-scalar matrix A is a linear combination
a·1 + b·A of the identity and A.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

theorem Matrix.eq_add_smul_of_commute_not_scalar {F : Type*} [Field F]
    {A M : Matrix (Fin 2) (Fin 2) F} (hA : ∀ s : F, A ≠ s • 1) (h : Commute M A) :
    ∃ a b : F, M = a • 1 + b • A := by
  have e : ∀ i j, (M * A) i j = (A * M) i j := fun i j => by rw [h.eq]
  have hZeroAux := e 0 0
  have hPair2 := e 0 1
  have hAux2 := e 1 0
  have hEleven := e 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hZeroAux hPair2 hAux2 hEleven
  by_cases hb : A 0 1 = 0
  · by_cases hc : A 1 0 = 0
    · have hDep2 : A 0 0 - A 1 1 ≠ 0 := by
        intro hDep2
        refine hA (A 0 0) ?_
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc, sub_eq_zero.mp hDep2]
      have hy : M 0 1 * (A 0 0 - A 1 1) = 0 := by
        linear_combination (-1 : F) * hPair2 + M 0 0 * hb - M 1 1 * hb
      have hz : M 1 0 * (A 0 0 - A 1 1) = 0 := by
        linear_combination hAux2 - M 1 1 * hc + M 0 0 * hc
      have hy' := (mul_eq_zero.mp hy).resolve_right hDep2
      have hz' := (mul_eq_zero.mp hz).resolve_right hDep2
      refine ⟨M 0 0 - (M 0 0 - M 1 1) / (A 0 0 - A 1 1) * A 0 0,
        (M 0 0 - M 1 1) / (A 0 0 - A 1 1), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, hy', hz']
      field_simp
      ring
    · refine ⟨M 0 0 - M 1 0 / A 1 0 * A 0 0, M 1 0 / A 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · field_simp
        linear_combination -hEleven
      · field_simp
      · field_simp
        linear_combination hAux2
  · refine ⟨M 0 0 - M 0 1 / A 0 1 * A 0 0, M 0 1 / A 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · field_simp
    · field_simp
      linear_combination -hZeroAux
    · field_simp
      linear_combination -hPair2
