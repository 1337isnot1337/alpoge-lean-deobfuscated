/- Reading edition
Defines convolveMatrix with entry 1 when r = i + j so multiplying a Kronecker
product of coefficient matrices yields product coefficients. Shows it intertwines
Kronecker products of symPowMatrix, evalRow, and multMatrix under degree bounds.
-/

module

public import P.Auxiliary.P.PolynomialMatricesAndFrobeniusData
import P.Auxiliary.S.SymmetricPowerPolynomialAction

@[expose] public section

open Polynomial
open scoped BigOperators Kronecker
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace SupportProducts
variable {A : Type} [CommRing A] {μ ι κ : Type}

def convolveMatrix (A : Type) [CommRing A] (e e' n : ℕ) : Matrix (Fin n) (Fin e × Fin e') A := fun r q =>
  if (r : ℕ) = q.1 + q.2 then 1 else 0

theorem mul_convolveMatrix_apply {e e' n : ℕ} (t : Matrix μ (Fin n) A) (m : μ) (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * convolveMatrix A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩ (fun r _ hr => ?_) (by simp)]
  · simp [convolveMatrix]
  · rw [convolveMatrix, ite_eq_right fun h' => hr (Fin.ext h'), mul_zero]

theorem convolveMatrix_mul_kronecker_coeff {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r : Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (convolveMatrix A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← PolynomialAction2.sum_coeff_mul_X_pow_eq hf, ← PolynomialAction2.sum_coeff_mul_X_pow_eq hf', Finset.sum_mul_sum]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, finsetSum_coeff, Matrix.kroneckerMap_apply, ht, ht']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow, convolveMatrix]
  simp

theorem convolveMatrix_mul_multMatrix_kronecker {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree + d' < e')
    (n : ℕ) : convolveMatrix A e e' n * multMatrix q (d + 1) e ⊗ₖ multMatrix q' (d' + 1) e' =
      multMatrix (q * q') (d + d' + 1) n * convolveMatrix A (d + 1) (d' + 1) (d + d' + 1) := by
  have deg {q : A[X]} {d e : ℕ} (hq : q.natDegree + d < e) (i : Fin (d + 1)) :
      degree (q * X ^ (i : ℕ)) < (e : WithBot ℕ) :=
    (PolynomialAction2.degree_mul_lt_add (q := q) le_rfl (PolynomialAction2.degree_X_pow_fin_lt i)).trans_le (Nat.cast_le.2 (by omega))
  ext r ⟨i, j⟩
  rw [convolveMatrix_mul_kronecker_coeff _ _ r i j (deg hq i) (deg hq' j) (fun _ => rfl) fun _ => rfl,
    mul_convolveMatrix_apply _ _ i j (by omega), multMatrix, mul_mul_mul_comm, pow_add]

theorem convolveMatrix_symPow_intertwine (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    convolveMatrix A (d + 1) (d' + 1) (d + d' + 1) * symPowMatrix g (d + 1) ⊗ₖ symPowMatrix g (d' + 1) =
      symPowMatrix g (d + d' + 1) * convolveMatrix A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [convolveMatrix_mul_kronecker_coeff _ _ r i j (PolynomialAction2.degree_linearForm_pow_mul_pow_lt g i) (PolynomialAction2.degree_linearForm_pow_mul_pow_lt g j) (fun _ => rfl) fun _ => rfl,
    mul_convolveMatrix_apply _ _ i j (by omega), symPowMatrix, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]

theorem evalRow_mul_convolveMatrix (p : A × A) (d d' : ℕ) :
    evalRow p (d + d' + 1) * convolveMatrix A (d + 1) (d' + 1) (d + d' + 1) =
      selectionMatrix A (fun _ : Unit => ((), ())) * evalRow p (d + 1) ⊗ₖ evalRow p (d' + 1) := by
  ext u ⟨i, j⟩
  rw [mul_convolveMatrix_apply _ _ i j (by omega), Matrix.mul_apply, Fintype.sum_subsingleton _ ((), ()),
    Matrix.kroneckerMap_apply, evalRow, evalRow, evalRow, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]
  simp [selectionMatrix]

end SupportProducts
end LocalModels
end AuxiliaryTheory
