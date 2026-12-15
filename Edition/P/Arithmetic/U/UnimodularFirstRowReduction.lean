/- Reading edition
Studies integer matrices with first row (1, s) and lower block W, computes their
determinant and congruence transforms, and builds a unimodular change of basis that makes
the first row small.
-/

module
public import P.Arithmetic.S.SchurComplementSiegelReduction
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace ArithmeticCore.HeightUnderFieldExtension

open Matrix

variable {g : ℕ}

def firstRowBlockMatrix (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  of (vecCons (vecCons 1 s) fun i => vecCons 0 (W i))

@[simp] private theorem firstRowBlockMatrix_zero_zero (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    firstRowBlockMatrix s W 0 0 = 1 := by simp [firstRowBlockMatrix]

@[simp] private theorem firstRowBlockMatrix_zero_succ (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) :
    firstRowBlockMatrix s W 0 j.succ = s j := by simp [firstRowBlockMatrix]

@[simp] private theorem firstRowBlockMatrix_succ_zero (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (i : Fin g) :
    firstRowBlockMatrix s W i.succ 0 = 0 := by simp [firstRowBlockMatrix]

@[simp] private theorem firstRowBlockMatrix_succ_succ (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (i j : Fin g) :
    firstRowBlockMatrix s W i.succ j.succ = W i j := by simp [firstRowBlockMatrix]

theorem det_firstRowBlockMatrix (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (firstRowBlockMatrix s W).det = W.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp only [firstRowBlockMatrix_succ_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    firstRowBlockMatrix_zero_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

private theorem congr_firstRowBlock_zero_zero (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : integralCongruence (firstRowBlockMatrix s W) Y 0 0 = Y 0 0 := by
  simp [integralCongruence, mul_apply, Fin.sum_univ_succ]

private theorem congr_firstRowBlock_zero_succ (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (j : Fin g) :
    integralCongruence (firstRowBlockMatrix s W) Y 0 j.succ = Y 0 0 * s j + ∑ i, Y 0 i.succ * W i j := by
  simp [integralCongruence, mul_apply, Fin.sum_univ_succ]

private theorem congr_firstRowBlock_succ_zero (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (i : Fin g) :
    integralCongruence (firstRowBlockMatrix s W) Y i.succ 0 = s i * Y 0 0 + ∑ k, (W k i : ℝ) * Y k.succ 0 := by
  simp [integralCongruence, mul_apply, Fin.sum_univ_succ]

private theorem congr_firstRowBlock_succ_succ (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (i j : Fin g) :
    integralCongruence (firstRowBlockMatrix s W) Y i.succ j.succ = (s i * Y 0 0 + ∑ k, (W k i : ℝ) * Y k.succ 0) * s j +
      ∑ m, (s i * Y 0 m.succ + ∑ k, (W k i : ℝ) * Y k.succ m.succ) * W m j := by
  simp [integralCongruence, mul_apply, Fin.sum_univ_succ]

private theorem schur_sum_identity {y a b : ℝ} (hy : y ≠ 0) (r u v : Fin g → ℝ) (T : Matrix (Fin g) (Fin g) ℝ) :
    (a * y + ∑ k, u k * r k) * b + ∑ m, (a * r m + ∑ k, u k * T k m) * v m -
        (a * y + ∑ k, u k * r k) * (y * b + ∑ m, r m * v m) / y =
      ∑ m, (∑ k, u k * (T k m - r k * r m / y)) * v m := by
  have h1 : ∑ m, (a * r m + ∑ k, u k * T k m) * v m =
      a * ∑ m, r m * v m + ∑ m, (∑ k, u k * T k m) * v m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hSumExpand : ∀ m, ∑ k, u k * (T k m - r k * r m / y) = ∑ k, u k * T k m - (∑ k, u k * r k) * r m / y :=
    fun m => by
      rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ m, (∑ k, u k * (T k m - r k * r m / y)) * v m =
      ∑ m, (∑ k, u k * T k m) * v m - (∑ k, u k * r k) * (∑ m, r m * v m) / y := by
    simp only [hSumExpand]
    calc ∑ m, ((∑ k, u k * T k m) - (∑ k, u k * r k) * r m / y) * v m
        = ∑ m, ((∑ k, u k * T k m) * v m - (∑ k, u k * r k) / y * (r m * v m)) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ m, (∑ k, u k * T k m) * v m - (∑ k, u k * r k) / y * ∑ m, r m * v m := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = _ := by ring
  rw [h1, h2]
  field_simp
  ring

theorem exists_unimodular_reducing_first_row {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Y.IsSymm) (h0 : 0 < Y 0 0)
    (W : Matrix (Fin g) (Fin g) ℤ) (hW : IsUnit W.det) :
    ∃ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det ∧ (∀ i, V i 0 = if i = 0 then 1 else 0) ∧
      integralCongruence V Y 0 0 = Y 0 0 ∧ (∀ j : Fin g, |integralCongruence V Y 0 j.succ| ≤ Y 0 0 / 2) ∧
        schurComplementZero (integralCongruence V Y) = integralCongruence W (schurComplementZero Y) := by
  have hr : ∀ k : Fin g, Y k.succ 0 = Y 0 k.succ := fun k => hY.apply 0 k.succ
  refine ⟨firstRowBlockMatrix (fun j => -round ((∑ i, Y 0 i.succ * W i j) / Y 0 0)) W, ?_, ?_,
    congr_firstRowBlock_zero_zero _ _ _, fun j => ?_, ?_⟩
  · rw [det_firstRowBlockMatrix]
    exact hW
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  · rw [congr_firstRowBlock_zero_succ]
    have h := abs_sub_round ((∑ i, Y 0 i.succ * W i j) / Y 0 0)
    have he : Y 0 0 * ((-round ((∑ i, Y 0 i.succ * W i j) / Y 0 0) : ℤ) : ℝ) + ∑ i, Y 0 i.succ * W i j =
        Y 0 0 * ((∑ i, Y 0 i.succ * W i j) / Y 0 0 - round ((∑ i, Y 0 i.succ * W i j) / Y 0 0)) := by
      push_cast
      field_simp
      ring
    rw [he, abs_mul, abs_of_pos h0]
    nlinarith
  · ext i j
    simp only [schurComplementZero, of_apply, congr_firstRowBlock_succ_succ, congr_firstRowBlock_succ_zero,
      congr_firstRowBlock_zero_succ, congr_firstRowBlock_zero_zero, hr]
    refine (schur_sum_identity h0.ne' (fun k => Y 0 k.succ) (fun k => (W k i : ℝ)) (fun m => (W m j : ℝ))
      (of fun k m => Y k.succ m.succ)).trans ?_
    simp [integralCongruence, mul_apply]

end ArithmeticCore.HeightUnderFieldExtension
