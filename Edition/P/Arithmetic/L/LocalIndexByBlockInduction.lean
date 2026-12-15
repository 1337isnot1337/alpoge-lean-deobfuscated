/- Reading edition
Derives the local preimage index formula by induction on matrix size using block
reduction, the scalar block determinant identity and finite-place bounds on matrix
products.
-/

import P.Arithmetic.S.SuccessiveMinimaAndLocalLatticeIndices
import P.Arithmetic.M.MixedEmbeddingCovolumeAndLocalIndices

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix

namespace LocalIndexFormulaFromBlockReduction

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

omit [NumberField F] in
theorem det_scalar_block_diagonal (d : F) (B : Matrix (Fin n) (Fin n) F) :
    (scalarBlockDiagonal d B).det = d * B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [scalarBlockDiagonal, Fin.succAbove_zero, of_apply, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul]
  congr 1

theorem finite_place_mul_entry_le_one (w : FinitePlace F) {A B : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i k, w (A i k) ≤ 1) (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) :
    w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine LocalLatticeDenominatorBound.finite_place_sum_le_one w _ _ fun j _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one

theorem local_preimage_index_fin_zero (w : FinitePlace F) (B : Matrix (Fin 0) (Fin 0) F) :
    localPreimageIndex w B = 1 := by
  rw [localPreimageIndex, AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
  intro a _ k
  exact k.elim0

end LocalIndexFormulaFromBlockReduction

open LocalIndexFormulaFromBlockReduction in
theorem local_index_of_block_reduction : LocalIndexFormulaFromBlockReduction := by
  intro hP hU hB hE F _ _ n
  induction n with
  | zero =>
    intro w B _ _
    simp [local_preimage_index_fin_zero, Matrix.det_isEmpty]
  | succ n ih =>
    intro w B hDetAux4 hint
    obtain ⟨U, V, d, B', hU', hV', heq, hB'⟩ := hE F n w B hint
    have hidx : localPreimageIndex w B = localPreimageIndex w (U * B * V) := by
      rw [(hU F _ w V (U * B) hV').2, (hU F _ w U B hU').1]
    have hDetMul : (U * B * V).det = U.det * B.det * V.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    have hU3 : U.det ≠ 0 := fun h => by simpa [h] using hU'.2
    have hV0 : V.det ≠ 0 := fun h => by simpa [h] using hV'.2
    have hNonvanishing : d * B'.det = U.det * B.det * V.det := by
      rw [← det_scalar_block_diagonal, ← heq, hDetMul]
    have hProdBound : d * B'.det ≠ 0 := by
      rw [hNonvanishing]; exact mul_ne_zero (mul_ne_zero hU3 hDetAux4) hV0
    have hd : d ≠ 0 := left_ne_zero_of_mul hProdBound
    have hBPrimeNonneg : B'.det ≠ 0 := right_ne_zero_of_mul hProdBound
    have hint' : ∀ i k, w ((U * B * V) i k) ≤ 1 :=
      finite_place_mul_entry_le_one w (finite_place_mul_entry_le_one w hU'.1 hint) hV'.1
    have hdAux : w d ≤ 1 := by
      have := hint' 0 0
      rwa [heq] at this
    have hDetEq3 : w B.det = w d * w B'.det := by
      rw [← map_mul, hNonvanishing, map_mul, map_mul, hU'.2, hV'.2, one_mul, mul_one]
    rw [hidx, heq, hB, Nat.cast_mul, hP F w d hd hdAux, ih w B' hBPrimeNonneg hB', hDetEq3, mul_inv]
