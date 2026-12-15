import RationalAbc.RecursiveGrid.ShiftData
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Derivation.Basic

/-!
# Treating one variable as an indeterminate

Project 11, Q.M19258. Reading of Alpöge–Anonymous–Claude.
Separate one variable by replacing it with T. Its coefficients
avoid the selected variable, so evaluation there detects the zero
polynomial. Differentiating the evaluation has two contributions,
one from the coefficients and one from the argument.
-/

open RationalAbcReading.WeightedCount.Support

set_option linter.unusedSectionVars false

noncomputable section
namespace RationalAbcReading.Preliminary.GridShift
namespace SlotDerivation
open MvPolynomial
open scoped Polynomial

section Theta
variable {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ]

def singleVariable (v : σ) : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X] :=
  aeval fun u => if u = v then Polynomial.X else Polynomial.C (X u)

theorem singleVariable_self (v : σ) : singleVariable (k := k) v (X v) = Polynomial.X := by simp [singleVariable]

theorem eval_singleVariable (v : σ) (f : MvPolynomial σ k) : (singleVariable v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [singleVariable, Polynomial.algebraMap_apply]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f u hf =>
    rw [map_mul, Polynomial.eval_mul, hf]
    simp only [singleVariable, aeval_X]
    split_ifs with h <;> simp [h]

theorem singleVariable_omitted {v : σ} {s : Set σ} (hv : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : singleVariable v g = Polynomial.C g := by
  rw [supported_eq_adjoin_X] at hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    have : u ≠ v := fun h => hv (h ▸ hu)
    simp [singleVariable, this]
  | algebraMap r => simp [singleVariable, Polynomial.algebraMap_apply]
  | add x y _ _ hx hy => rw [map_add, hx, hy, Polynomial.C_add]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy, Polynomial.C_mul]

def CoefficientsIn (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem CoefficientsIn.add (hP : CoefficientsIn S P) (hQ : CoefficientsIn S Q) : CoefficientsIn S (P + Q) := fun r => by
  rw [Polynomial.coeff_add]; exact S.add_mem (hP r) (hQ r)

theorem CoefficientsIn.sub (hP : CoefficientsIn S P) (hQ : CoefficientsIn S Q) : CoefficientsIn S (P - Q) := fun r => by
  rw [Polynomial.coeff_sub]; exact S.sub_mem (hP r) (hQ r)

theorem CoefficientsIn.mul (hP : CoefficientsIn S P) (hQ : CoefficientsIn S Q) : CoefficientsIn S (P * Q) := fun r => by
  rw [Polynomial.coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _)

theorem CoefficientsIn.C {a : MvPolynomial σ k} (ha : a ∈ S) : CoefficientsIn S (Polynomial.C a) := fun r => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

theorem CoefficientsIn.X_pow (m : ℕ) : CoefficientsIn S (Polynomial.X ^ m) := fun r => by
  rw [Polynomial.coeff_X_pow]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem CoefficientsIn.X : CoefficientsIn S Polynomial.X := by
  simpa using CoefficientsIn.X_pow (S := S) 1

theorem CoefficientsIn.derivative (hP : CoefficientsIn S P) : CoefficientsIn S (Polynomial.derivative P) := fun r => by
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (S.natCast_mem r) S.one_mem)

theorem coefficients_outside_variable {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    CoefficientsIn (supported k (s \ {v})) (singleVariable v f) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases h : u = v
    · simp only [singleVariable, aeval_X, h, if_true]; exact CoefficientsIn.X
    · simp only [singleVariable, aeval_X, h, if_false]
      exact CoefficientsIn.C (X_mem_supported.mpr ⟨hu, h⟩)
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply]
    exact CoefficientsIn.C (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

theorem singleVariable_eval {v : σ} {s : Set σ} (hv : v ∉ s) (hP : CoefficientsIn (supported k s) P) :
    singleVariable v (P.eval (X v)) = P := by
  calc singleVariable v (P.eval (X v))
      = singleVariable v (∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * X v ^ r) := by
        rw [Polynomial.eval_eq_sum_range]
    _ = ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r := by
        simp only [map_sum, map_mul, map_pow, singleVariable_omitted hv (hP _), singleVariable_self]
    _ = P := P.as_sum_range_C_mul_X_pow.symm

theorem zero_of_eval_zero {v : σ} {s : Set σ} (hv : v ∉ s) (hP : CoefficientsIn (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← singleVariable_eval hv hP, h, map_zero]

end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def deriveCoefficients (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem coeff_deriveCoefficients (δ : Derivation k A A) (P : A[X]) (r : ℕ) : (deriveCoefficients δ P).coeff r = δ (P.coeff r) := by
  classical
  simp only [deriveCoefficients, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]

theorem derive_eval (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (deriveCoefficients δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have hd : Polynomial.derivative P = ∑ r ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff r * r) * Polynomial.X ^ (r - 1) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, Polynomial.derivative_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, hd, deriveCoefficients]
  simp only [map_sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

end Dc

end SlotDerivation
end RationalAbcReading.Preliminary.GridShift
