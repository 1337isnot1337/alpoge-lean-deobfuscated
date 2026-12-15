import RationalAbc.LocalEstimate.SectionTransfer
import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Interpreting a coefficient column as a vector-valued polynomial

The entry xᵢ contributes Xⁱ ⊗ xᵢ. If column j of a matrix lists the
coefficients of fⱼ through degree e−1, its product with x represents
the sum of fⱼ ⊗ xⱼ provided each fⱼ has degree below e or xⱼ = 0.
This covers multiplication by a polynomial and translation into
powers of a local parameter.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial TensorProduct RationalAbcReading.LocalGeometry.LinearSystems
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

open JetSteps
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

-- Project 11 · P.M77634 · lines 17–34
variable (K) in
def vectorPolynomial (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (embedPolynomial (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i

theorem vectorPolynomial_sum (e : ℕ) (x : Fin e → W) :
    vectorPolynomial K e x = ∑ i : Fin e, embedPolynomial (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp only [vectorPolynomial, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, mk_apply]

theorem vectorPolynomial_matrix {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    vectorPolynomial K e (matrixAction W t x) = ∑ j, embedPolynomial (f j) ⊗ₜ x j := by
  simp only [vectorPolynomial_sum, matrixAction_apply, tmul_sum, ← smul_tmul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hj | hj
  · rw [← sum_tmul]
    congr 1
    conv_rhs => rw [← (f j).sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) hj, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
  · simp [hj]

-- Project 11 · P.M77634 · lines 36–40 via P.M56262 lines 15–16, 23–27
theorem vectorPolynomial_multiply {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    vectorPolynomial K e' (matrixAction W (multiply q e e') x) = embedPolynomial q • vectorPolynomial K e x := by
  have column_degree (j : Fin e) : (q * X ^ (j : ℕ)).degree < (e' : WithBot ℕ) := by
    have bound := natDegree_mul_le (p := q) (q := X ^ (j : ℕ))
    rw [natDegree_X_pow] at bound
    have les : (q * X ^ (j : ℕ)).natDegree < e' := by omega
    exact degree_le_natDegree.trans_lt (by exact_mod_cast les)
  rw [vectorPolynomial_matrix (fun i : Fin e => q * X ^ (i : ℕ)) (multiply q e e') (fun _ _ => rfl)
    x fun j => .inl (column_degree j), vectorPolynomial_sum, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

-- Project 11 · P.M77634 · lines 42–49
theorem vectorPolynomial_translate (c : K) (e : ℕ) (u : Fin e → W) :
    vectorPolynomial K e (matrixAction W (changeMatrix (nodeMatrix (c : OnePoint K)) e) u) =
      ∑ j : Fin e, embedPolynomial ((X - C c) ^ (j : ℕ)) ⊗ₜ u j := by
  have column_degree (j : Fin e) : ((X - C c) ^ (j : ℕ)).degree < (e : WithBot ℕ) := by
    have h : ((X - C c) ^ (j : ℕ)).natDegree < e := by simp [natDegree_pow]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast h)
  refine vectorPolynomial_matrix _ _ (fun r j => ?_) u fun j => .inl (column_degree j)
  simp [changeMatrix, linearForm, nodeMatrix, sub_eq_add_neg]

theorem vectorPolynomial_value (c : K) (e : ℕ) (x : Fin e → W) :
    HasValue c (vectorPolynomial K e x) (matrixAction W (evaluation (c, 1) e) x ()) := by
  rw [vectorPolynomial_sum, matrixAction_apply]
  exact value_sum _ fun i _ => by simpa [evaluation] using value_polynomial_tensor c (X ^ (i : ℕ)) (x i)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
