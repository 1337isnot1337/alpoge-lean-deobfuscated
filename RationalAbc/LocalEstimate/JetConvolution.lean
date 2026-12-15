import RationalAbc.LocalEstimate.HomogeneousJets
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Multiplying two homogeneous jets

A product of polynomials has coefficient r equal to the sum over
all i + j = r of the products of their coefficients. The Kronecker
product assembles those pairwise products, and the convolution
matrix performs the summation. The last two identities express
that substitution and evaluation both commute with multiplication.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial RationalAbcReading.LocalGeometry.LinearSystems
open scoped Kronecker
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {A : Type} [CommRing A] {μ ι κ : Type}

-- Project 11 · P.M51964 · lines 16–32
/-- Add indices and discard terms of degree at least n. -/
def convolution (A : Type) [CommRing A] (e e' n : ℕ) : Matrix (Fin n) (Fin e × Fin e') A := fun r q =>
  if (r : ℕ) = q.1 + q.2 then 1 else 0

theorem mul_convolution_apply {e e' n : ℕ} (t : Matrix μ (Fin n) A) (m : μ) (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * convolution A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩ (fun r _ hr => ?_) (by simp)]
  · simp [convolution]
  · rw [convolution, ite_eq_right fun h' => hr (Fin.ext h'), mul_zero]

theorem convolution_kronecker_apply {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r : Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (convolution A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← sum_column hf, ← sum_column hf', Finset.sum_mul_sum]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, finsetSum_coeff, Matrix.kroneckerMap_apply, ht, ht']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow, convolution]
  simp

-- Project 11 · P.M51964 · lines 34–42
/-- The two bounds ensure neither intermediate product loses coefficients. -/
theorem convolution_multiply {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree + d' < e')
    (n : ℕ) : convolution A e e' n * multiply q (d + 1) e ⊗ₖ multiply q' (d' + 1) e' =
      multiply (q * q') (d + d' + 1) n * convolution A (d + 1) (d' + 1) (d + d' + 1) := by
  have deg {q : A[X]} {d e : ℕ} (hq : q.natDegree + d < e) (i : Fin (d + 1)) :
      degree (q * X ^ (i : ℕ)) < (e : WithBot ℕ) :=
    (degree_product_lt (q := q) le_rfl (degree_index_lt i)).trans_le (Nat.cast_le.2 (by omega))
  ext r ⟨i, j⟩
  rw [convolution_kronecker_apply _ _ r i j (deg hq i) (deg hq' j) (fun _ => rfl) fun _ => rfl,
    mul_convolution_apply _ _ i j (by omega), multiply, mul_mul_mul_comm, pow_add]

-- Project 11 · P.M51964 · lines 44–59
theorem convolution_changeMatrix (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    convolution A (d + 1) (d' + 1) (d + d' + 1) * changeMatrix g (d + 1) ⊗ₖ changeMatrix g (d' + 1) =
      changeMatrix g (d + d' + 1) * convolution A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [convolution_kronecker_apply _ _ r i j (degree_column_lt g i) (degree_column_lt g j) (fun _ => rfl) fun _ => rfl,
    mul_convolution_apply _ _ i j (by omega), changeMatrix, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]

theorem evaluation_convolution (p : A × A) (d d' : ℕ) :
    evaluation p (d + d' + 1) * convolution A (d + 1) (d' + 1) (d + d' + 1) =
      selectionMatrix A (fun _ : Unit => ((), ())) * evaluation p (d + 1) ⊗ₖ evaluation p (d' + 1) := by
  ext u ⟨i, j⟩
  rw [mul_convolution_apply _ _ i j (by omega), Matrix.mul_apply, Fintype.sum_subsingleton _ ((), ()),
    Matrix.kroneckerMap_apply, evaluation, evaluation, evaluation, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]
  simp [selectionMatrix]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
