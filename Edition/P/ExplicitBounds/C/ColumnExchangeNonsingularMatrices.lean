/- Reading edition
Given two invertible square matrices, finds a permutation so that every matrix built from
the first k permuted columns of one and remaining columns of the other stays invertible.
-/

import Mathlib.LinearAlgebra.Matrix.Adjugate

section

namespace ArithBounds.ColumnExchange

open Matrix

variable {K : Type} {s : ℕ}

private def mixedColumnMatrix (M N : Matrix (Fin s) (Fin s) K) (π : Equiv.Perm (Fin s))
    (k : ℕ) : Matrix (Fin s) (Fin s) K :=
  of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i

private theorem exists_column_replace_det_ne_zero [Field K] {A M : Matrix (Fin s) (Fin s) K}
    (hA : A.det ≠ 0) (hM : M.det ≠ 0) (k : Fin s) :
    ∃ j, (A.updateCol k fun a => M a j).det ≠ 0 := by
  by_contra! h
  have hAdjMulRowZero : ∀ j, (A.adjugate * M) k j = 0 := fun j => by
    rw [← h j, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [mul_apply, mulVec, dotProduct]
  have := det_eq_zero_of_row_eq_zero k hAdjMulRowZero
  rw [det_mul, det_adjugate] at this
  exact mul_ne_zero (pow_ne_zero _ hA) hM this

private theorem exists_perm_mixed_det_ne_zero_upto [Field K] {M N : Matrix (Fin s) (Fin s) K}
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∀ k ≤ s, ∃ π : Equiv.Perm (Fin s), ∀ k' ≤ k, (mixedColumnMatrix M N π k').det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    refine fun _ => ⟨1, fun k' hk' => ?_⟩
    obtain rfl := Nat.le_zero.mp hk'
    convert hN using 2
    ext a i
    simp [mixedColumnMatrix]
  | succ k ih =>
    intro hk
    obtain ⟨π, hπ⟩ := ih (by omega)
    obtain ⟨c, hc⟩ : ∃ c : Fin s, (c : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨j, hj⟩ := exists_column_replace_det_ne_zero (hπ k le_rfl) hM c
    obtain ⟨m, rfl⟩ : ∃ m, π m = j := ⟨π.symm j, π.apply_symm_apply j⟩
    have hkLeM : k ≤ (m : ℕ) := by
      by_contra! hlt
      have hmNeC : m ≠ c := fun h => by omega
      refine hj (det_zero_of_column_eq hmNeC fun a => ?_)
      simp [mixedColumnMatrix, updateCol_ne hmNeC, hlt]
    have hSwapFixesPrefix : ∀ i : Fin s, (i : ℕ) < k → (π * Equiv.swap c m) i = π i := fun i hi => by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    refine ⟨π * Equiv.swap c m, fun k' hk' => ?_⟩
    rcases Nat.lt_or_eq_of_le hk' with hlt | rfl
    · convert hπ k' (by omega) using 2
      ext a i
      simp only [mixedColumnMatrix, of_apply]
      split_ifs with h
      · rw [hSwapFixesPrefix i (by omega)]
      · rfl
    · convert hj using 2
      ext a i
      rcases eq_or_ne i c with rfl | hi
      · simp [mixedColumnMatrix, hc]
      · have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext (h.trans hc.symm))
        by_cases hlt : (i : ℕ) < k
        · simp [mixedColumnMatrix, updateCol_ne hi, hlt, hlt.le,
            Equiv.swap_apply_of_ne_of_ne hi (show i ≠ m by omega)]
        · simp [mixedColumnMatrix, updateCol_ne hi, hlt, show ¬ (i : ℕ) ≤ k by omega]

theorem exists_perm_all_mixed_det_ne_zero {K : Type} [Field K] {s : ℕ}
    (M N : Matrix (Fin s) (Fin s) K)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) : ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ,
      (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0 := by
  obtain ⟨π, hπ⟩ := exists_perm_mixed_det_ne_zero_upto hM hN s le_rfl
  refine ⟨π, fun k => ?_⟩
  rcases le_or_gt k s with hk | hk
  · exact hπ k hk
  · convert hπ s le_rfl using 2
    ext a i
    simp [mixedColumnMatrix, lt_trans i.isLt hk]

end ArithBounds.ColumnExchange
