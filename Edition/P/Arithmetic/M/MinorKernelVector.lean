/- Reading edition
Proves index injectivity for nonsingular submatrices and first-row determinant expansion,
then constructs a nonzero kernel vector of an underdetermined matrix whose entries are
signed minors.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions

namespace ArithmeticCore.WeightedCopyFamily

namespace ExistsKernelVectorOfSignedMinors

variable {μ ν F : Type} [Field F]

theorem row_injective_of_det_ne_zero {r : ℕ} (M : Matrix μ ν F) (a : Fin r → μ) (b : Fin r → ν)
    (h : (M.submatrix a b).det ≠ 0) : Function.Injective a := by
  intro i j hij
  by_contra hNonzero
  exact h (Matrix.det_zero_of_row_eq hNonzero (by ext k; simp [hij]))

theorem col_injective_of_det_ne_zero {r : ℕ} (M : Matrix μ ν F) (a : Fin r → μ) (b : Fin r → ν)
    (h : (M.submatrix a b).det ≠ 0) : Function.Injective b := by
  intro i j hij
  by_contra hNonzero
  exact h (Matrix.det_zero_of_column_eq hNonzero (by intro k; simp [hij]))

theorem det_submatrix_cons_row {r : ℕ} (M : Matrix μ ν F) (i : μ) (a : Fin r → μ) (c : Fin (r + 1) → ν) :
    (M.submatrix (Fin.cons i a) c).det =
      ∑ k, M i (c k) * ((-1) ^ (k : ℕ) * (M.submatrix a (c ∘ k.succAbove)).det) := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrows : (Fin.cons i a : Fin (r + 1) → μ) ∘ Fin.succ = a := funext fun k => Fin.cons_succ _ _ _
  simp only [Matrix.submatrix_apply, Fin.cons_zero, Matrix.submatrix_submatrix, hrows]
  ring

end ExistsKernelVectorOfSignedMinors

open ExistsKernelVectorOfSignedMinors in
theorem exists_kernel_vector_of_signed_minors : ExistsKernelVectorOfSignedMinors := by
  classical
  intro μ ν F _ _ _ M hcard
  let Q : ℕ → Prop := fun n => ∃ (a : Fin n → μ) (b : Fin n → ν), (M.submatrix a b).det ≠ 0
  have hBase : Q 0 := ⟨Fin.elim0, Fin.elim0, by simp [Matrix.det_isEmpty]⟩
  set r := Nat.findGreatest Q (Fintype.card μ) with hr
  have hRLeCard : r ≤ Fintype.card μ := Nat.findGreatest_le _
  obtain ⟨a, b, hab⟩ : Q r := Nat.findGreatest_spec (Nat.zero_le _) hBase
  have hmax : ∀ (a' : Fin (r + 1) → μ) (b' : Fin (r + 1) → ν), (M.submatrix a' b').det = 0 := by
    intro a' b'
    by_contra hNonzero
    have hle : r + 1 ≤ Fintype.card μ := by
      simpa using Fintype.card_le_of_injective a' (row_injective_of_det_ne_zero M a' b' hNonzero)
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) hle ⟨a', b', hNonzero⟩
  have hb := col_injective_of_det_ne_zero M a b hab
  obtain ⟨freshIdx, hj0⟩ : ∃ freshIdx, freshIdx ∉ Set.range b := by
    by_contra h
    push Not at h
    have : Fintype.card ν ≤ r := by simpa using Fintype.card_le_of_surjective b fun j => h j
    omega
  set c : Fin (r + 1) → ν := Fin.cons freshIdx b with hcDef12
  have hc : Function.Injective c := Fin.cons_injective_iff.2 ⟨hj0, hb⟩
  set w : Fin (r + 1) → F := fun k => (-1) ^ (k : ℕ) * (M.submatrix a (c ∘ k.succAbove)).det with hMatrixDef4
  set u : ν → F := fun j => ∑ k, if c k = j then w k else 0 with huDef11
  have hu : ∀ k, u (c k) = w k := by intro k; simp [huDef11, hc.eq_iff]
  refine ⟨r, u, hRLeCard, ?_, ?_, ?_⟩
  · intro h0
    have hcols : c ∘ Fin.succ = b := funext fun k => by simp [hcDef12]
    have h1 := hu 0
    rw [h0] at h1
    apply hab
    simpa [hMatrixDef4, hcols] using h1.symm
  · ext i
    have hMaxBound := det_submatrix_cons_row M i a c
    rw [hmax] at hMaxBound
    simp only [Matrix.mulVec, dotProduct, huDef11, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ hMaxBound.symm
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_ite, hMatrixDef4]
  · intro j
    by_cases hj : ∃ k, c k = j
    · obtain ⟨k, rfl⟩ := hj
      right
      refine ⟨a, c ∘ k.succAbove, ?_⟩
      rw [hu k]
      rcases neg_one_pow_eq_or F (k : ℕ) with h | h <;> simp [hMatrixDef4, h]
    · left
      push Not at hj
      simp [huDef11, hj]

end ArithmeticCore.WeightedCopyFamily
