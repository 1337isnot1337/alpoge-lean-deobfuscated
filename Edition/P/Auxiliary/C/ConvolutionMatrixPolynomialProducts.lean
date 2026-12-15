/- Reading edition
Defines the convolution matrix summing index pairs and shows it intertwines Kronecker
products of multiplication, symmetric power and evaluation matrices with their product
polynomial counterparts.
-/

module
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
import P.Auxiliary.P.PolynomialCoefficientMatrices

@[expose] public section

open Polynomial
open scoped BigOperators Kronecker
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace FiltrationTheory2
variable {A : Type} [CommRing A] {μ ι κ : Type}

def convolveMatrix (A : Type) [CommRing A] (e e' n : ℕ) : Matrix (Fin n) (Fin e × Fin e') A := fun r q =>
  if (r : ℕ) = q.1 + q.2 then 1 else 0

theorem mul_convolveMatrix_apply {e e' n : ℕ} (t : Matrix μ (Fin n) A) (m : μ) (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * convolveMatrix A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩] <;> simp_all [convolveMatrix, Fin.ext_iff]

theorem convolveMatrix_mul_kronecker_coeff {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r :
    Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (convolveMatrix A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← PolynomialAction2.sum_coeff_mul_X_pow_eq hf,
    ← PolynomialAction2.sum_coeff_mul_X_pow_eq hf']
  rw [Finset.sum_mul_sum, finsetSum_coeff, Matrix.mul_apply,
      Fintype.sum_prod_type]; simp only [finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow]
  simp only [convolveMatrix, Matrix.kroneckerMap_apply, ht, ht']; split_ifs <;> ring_nf

theorem convolveMatrix_mul_multMatrix_kronecker {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree
    + d' < e')
    (n : ℕ) : convolveMatrix A e e' n * multMatrix q (d + 1) e ⊗ₖ multMatrix q' (d' + 1) e' =
      multMatrix (q * q') (d + d' + 1) n * convolveMatrix A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  have deg {p : A[X]} {c e : ℕ} (k : Fin (c + 1)) (h : p.natDegree + c < e) :
      (p * X ^ (k : ℕ)).degree < ((e : ℕ) : WithBot ℕ) :=
    (PolynomialAction2.degree_mul_lt_add le_rfl (PolynomialAction2.degree_X_pow_fin_lt k)).trans_le
      (by exact_mod_cast (show c + 1 + p.natDegree ≤ e by omega))
  rw [mul_convolveMatrix_apply _ _ _ _ (by omega),
    convolveMatrix_mul_kronecker_coeff _ _ _ _ _ (deg i hq) (deg j hq') (fun _ => rfl) (fun _ => rfl)]
  simp only [multMatrix, pow_add]; ring_nf

theorem convolveMatrix_symPow_intertwine (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    convolveMatrix A (d + 1) (d' + 1) (d + d' + 1) * symPowMatrix g (d + 1) ⊗ₖ symPowMatrix g (d' + 1) =
      symPowMatrix g (d + d' + 1) * convolveMatrix A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [mul_convolveMatrix_apply _ _ _ _ (by omega), convolveMatrix_mul_kronecker_coeff _ _ _ _ _
      (PolynomialAction2.degree_linearForm_pow_mul_pow_lt g i)
    (PolynomialAction2.degree_linearForm_pow_mul_pow_lt g j) (fun _ => rfl) (fun _ => rfl)]
  simp only [symPowMatrix]
  rw [show d + d' + 1 - 1 - (i + j : ℕ) = (d + 1 - 1 - i) + (d' + 1 - 1 - j) by omega]
  congr 1; ring_nf

theorem evalRow_mul_convolveMatrix (p : A × A) (d d' : ℕ) :
    evalRow p (d + d' + 1) * convolveMatrix A (d + 1) (d' + 1) (d + d' + 1) =
      selectionMatrix A (fun _ : Unit => ((), ())) * evalRow p (d + 1) ⊗ₖ evalRow p (d' + 1) := by
  ext r ⟨i, j⟩
  rw [mul_convolveMatrix_apply _ _ _ _ (by omega)]; simp [Matrix.mul_apply, selectionMatrix, evalRow,
      Matrix.kroneckerMap_apply]
  rw [show d + d' - (i + j : ℕ) = (d - i) + (d' - j) by omega]; ring_nf

end FiltrationTheory2
end LocalModels
end AuxiliaryTheory
