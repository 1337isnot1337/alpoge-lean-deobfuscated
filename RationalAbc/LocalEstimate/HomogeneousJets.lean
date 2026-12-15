import RationalAbc.LocalEstimate.JetSteps
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Changing the coordinates of homogeneous jets

A column of length e represents a polynomial of degree below e.
For e > 0 we can also read it as a homogeneous form of degree e − 1
in two variables. Row j of the monomial list corresponds to
X^j Y^(e−1−j). Thus even a polynomial of small actual degree must
be homogenized to the prescribed degree when evaluating at infinity.

The change matrix substitutes the two linear forms given by the
rows of g. Successive substitutions compose in reverse order.
This calculation works over a commutative ring. Only the final
determinant test is stated for a field.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial Matrix
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {A : Type} [CommRing A]

-- Project 11 · P.M85138 · lines 13–38
/-- The first e coefficients, starting at degree zero. -/
def coefficientColumn (e : ℕ) (f : A[X]) : Fin e → A := fun i => f.coeff i

theorem sum_column {f : A[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ i : Fin e, C (f.coeff i) * X ^ (i : ℕ) = f := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast not_lt.1 h))).symm

theorem degree_product_lt {q f : A[X]} {m e : ℕ} (hq : q.natDegree ≤ m) (hf : f.degree < e) :
    (q * f).degree < (e + m : ℕ) := by
  refine (degree_mul_le q f).trans_lt ?_
  rw [Nat.cast_add, add_comm (e : WithBot ℕ)]
  exact (add_le_add_left (degree_le_of_natDegree_le hq) _).trans_lt (WithBot.add_lt_add_left (by simp) hf)

theorem degree_index_lt {e : ℕ} (i : Fin e) : (X ^ (i : ℕ) : A[X]).degree < e :=
  (degree_X_pow_le _).trans_lt (by exact_mod_cast i.2)

theorem multiply_column (q : A[X]) {f : A[X]} {e : ℕ} (hf : f.degree < e) (e' : ℕ) :
    multiply q e e' *ᵥ coefficientColumn e f = coefficientColumn e' (q * f) := by
  funext r
  conv_rhs => rw [← sum_column hf]
  simp only [mulVec, dotProduct, multiply, coefficientColumn, Finset.mul_sum, finsetSum_coeff, mul_left_comm q, coeff_C_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

-- Project 11 · P.M85138 · lines 40–61
theorem degree_linearForm (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : (linearForm g i).natDegree ≤ 1 := natDegree_linear_le

theorem degree_linearForm_pow (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) : (linearForm g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (degree_linearForm g i)

theorem degree_column_lt (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (j : Fin e) :
    (linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j)).degree < e := by
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
  have h₀ := degree_linearForm_pow g 0 j
  have h₁ := degree_linearForm_pow g 1 (e - 1 - j)
  omega

theorem exists_polynomial {e : ℕ} (x : Fin e → A) : ∃ f : A[X], f.degree < e ∧ x = coefficientColumn e f := by
  refine ⟨∑ i, C (x i) * X ^ (i : ℕ), ?_, funext fun i => ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 i.2)
  · simp [coefficientColumn, Fin.val_inj]

theorem eq_of_columns {e : ℕ} {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e)
    (h : coefficientColumn e f = coefficientColumn e f') : f = f' := by
  rw [← sum_column hf, ← sum_column hf']
  exact Finset.sum_congr rfl fun i _ => congrArg (C · * _) (congrFun h i)

-- Project 11 · P.M85138 · lines 63–85
/-- Homogenize to degree d and evaluate, discarding all coefficients above d. -/
def homogeneousAt (p : A × A) (d : ℕ) (f : A[X]) : A := MvPolynomial.eval ![p.1, p.2] (f.homogenize d)

theorem homogeneousAt_sum (p : A × A) (d : ℕ) (f : A[X]) :
    homogeneousAt p d f = ∑ i : Fin (d + 1), p.1 ^ (i : ℕ) * p.2 ^ (d - i) * f.coeff i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * f.coeff i), homogeneousAt, homogenize, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, mul_comm]

theorem homogeneousAt_mul (p : A × A) {f f' : A[X]} {d d' : ℕ} (h : f.natDegree ≤ d) (h' : f'.natDegree ≤ d') :
    homogeneousAt p (d + d') (f * f') = homogeneousAt p d f * homogeneousAt p d' f' := by
  rw [homogeneousAt, homogenize_mul _ _ h h', map_mul, homogeneousAt, homogeneousAt]

theorem homogeneousAt_linearForm (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    homogeneousAt p 1 (linearForm g i) = g i 0 * p.1 + g i 1 * p.2 := by
  simp [homogeneousAt_sum, linearForm, coeff_X, coeff_C]
  ring

theorem homogeneousAt_linearForm_pow (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    homogeneousAt p n (linearForm g i ^ n) = (g i 0 * p.1 + g i 1 * p.2) ^ n := by
  induction n with
  | zero => simp [homogeneousAt_sum]
  | succ n ih => rw [pow_succ, homogeneousAt_mul p (degree_linearForm_pow g i n) (degree_linearForm g i), ih, homogeneousAt_linearForm, pow_succ]

-- Project 11 · P.M85138 · lines 87–102
theorem map_linearForm {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    (linearForm g i).map φ = linearForm (g.map φ) i := by
  simp [linearForm]

theorem map_changeMatrix {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (changeMatrix g e).map φ = changeMatrix (g.map φ) e := by
  ext i j
  simp only [Matrix.map_apply, changeMatrix, ← map_linearForm, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map]

/-- Evaluate a transformed column by moving the query instead. -/
theorem evaluation_changeMatrix (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : evaluation p e * changeMatrix γ e =
    evaluation (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  have h := homogeneousAt_mul p (degree_linearForm_pow γ 0 j) (degree_linearForm_pow γ 1 (d - j))
  rw [homogeneousAt_linearForm_pow, homogeneousAt_linearForm_pow, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2), homogeneousAt_sum] at h
  exact h

-- Project 11 · P.M85138 · lines 104–130
theorem changeMatrix_column (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (y : Fin e → A) :
    changeMatrix g e *ᵥ y = coefficientColumn e (∑ j, C (y j) * (linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j))) := by
  funext i
  simp only [mulVec, dotProduct, changeMatrix, coefficientColumn, finsetSum_coeff, coeff_C_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem linearForm_mul (g γ : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    linearForm (g * γ) i = C (g i 0) * linearForm γ 0 + C (g i 1) * linearForm γ 1 := by
  simp only [linearForm, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  ring

/-- Substitution is contravariant. To see matrix equality, apply the
previous evaluation identity over the polynomial ring, taking as query
the two linear forms associated to γ. -/
theorem changeMatrix_mul (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : changeMatrix (g * γ) e = changeMatrix γ e * changeMatrix g e := by
  ext i j
  have h := congrFun₂ (evaluation_changeMatrix (g.map C) (linearForm γ 0, linearForm γ 1) e) () j
  simp only [← map_changeMatrix, evaluation, Matrix.mul_apply, Matrix.map_apply, ← linearForm_mul] at h
  rw [changeMatrix, ← h, finsetSum_coeff, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => coeff_mul_C _ _ _

theorem changeMatrix_one (e : ℕ) : changeMatrix (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := by
  ext i j
  simp [changeMatrix, linearForm, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem det_changeMatrix_ne_zero {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    (changeMatrix g e).det ≠ 0 := by
  have h := congrArg det (changeMatrix_mul g g⁻¹ e)
  rw [Matrix.mul_nonsing_inv g hg.isUnit, changeMatrix_one, det_one, det_mul] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
