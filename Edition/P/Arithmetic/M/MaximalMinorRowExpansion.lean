/- Reading edition
Chooses a nonzero minor of maximal absolute value and uses Cramer's rule to express every
row in the selected rows with coefficients of absolute value at most one.
-/

import P.Arithmetic.L.LatticeMinimaAndCovolumeReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open Matrix

namespace MaximalMinorRowExpansion

variable {L ι : Type} {n : ℕ}

theorem updateRow_submatrix_eq_submatrix (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (r : Fin n) (l : ι) :
    (M.submatrix τ id).updateRow r (M l) = M.submatrix (Function.update τ r l) id := by
  ext i k
  by_cases h : i = r
  · subst h; simp
  · simp [updateRow_apply, h]

theorem cramer_transpose_eq_updated_row_det [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (l : ι) (r : Fin n) :
    cramer (M.submatrix τ id)ᵀ (M l) r = (M.submatrix (Function.update τ r l) id).det := by
  rw [cramer_apply, updateCol_transpose, det_transpose, updateRow_submatrix_eq_submatrix]

theorem row_expansion_by_minor_ratios [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (h : (M.submatrix τ id).det ≠ 0)
    (l : ι) (k : Fin n) :
    M l k = ∑ r, (M.submatrix (Function.update τ r l) id).det / (M.submatrix τ id).det *
      M (τ r) k := by
  have key := congrFun (mulVec_cramer (M.submatrix τ id)ᵀ (M l)) k
  rw [det_transpose] at key
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id, Pi.smul_apply,
    smul_eq_mul, cramer_transpose_eq_updated_row_det] at key
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h]
  rw [mul_comm, ← key]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end MaximalMinorRowExpansion

theorem maximal_minor_row_expansion : MaximalMinorRowExpansion := by
  intro L ι _ _ _ w n M ⟨τ₀, hTauHalf⟩
  have : Nonempty (Fin n → ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n → ι => w (M.submatrix τ id).det
  have hDetAux4 : (M.submatrix τ id).det ≠ 0 := by
    intro h
    have h₀ := hτ τ₀
    rw [h, map_zero] at h₀
    exact hTauHalf (w.eq_zero.mp (le_antisymm h₀ (w.nonneg _)))
  refine ⟨τ, hDetAux4, hτ, fun l => ⟨fun r => (M.submatrix (Function.update τ r l) id).det /
    (M.submatrix τ id).det, fun r => ?_, MaximalMinorRowExpansion.row_expansion_by_minor_ratios M τ hDetAux4 l⟩⟩
  rw [map_div₀]
  exact (div_le_one (w.pos hDetAux4)).mpr (hτ _)

end ArithmeticCore.FixedDegree2
