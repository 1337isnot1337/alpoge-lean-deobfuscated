import RationalAbc.LocalEstimate.SectionRows

/-!
# Moving the factor X−q through the local basis

Project 11, the affine case of P.M49581:34–45 and P.M86677:25–29.
In powers of X−n, multiplication by X−q sends the j-th basis element
to the next one plus (n−q) times itself. When n=q it just shifts
up one position, and evaluation at q reads the constant term.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems Polynomial
open Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {e : ℕ}

/-- Multiplication by X+a on e monomial coefficients. Locally use a = n−q. -/
def bidiagonal (a : K) (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) K :=
  fun i j => (if i = j.succ then 1 else 0) + (if i = j.castSucc then a else 0)

theorem bidiagonal_apply (a : K) (u : Fin e → W) (i : Fin (e + 1)) :
    matrixAction W (bidiagonal a e) u i =
      (if h : 0 < i.val then u ⟨i.val - 1, by omega⟩ else 0) +
      (if h : i.val < e then a • u ⟨i.val, h⟩ else 0) := by
  simp only [matrixAction_apply, bidiagonal, add_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_add_distrib]
  congr 1
  · by_cases h : 0 < i.val
    · let r : Fin e := ⟨i.val - 1, by omega⟩
      have same : ∀ j : Fin e, i = j.succ ↔ r = j := by
        intro j
        simp only [Fin.ext_iff, Fin.val_succ, r]
        omega
      simp [same, h, r]
    · have never : ∀ j : Fin e, i ≠ j.succ := fun j eq => by rw [eq] at h; simp at h
      simp [never, h]
  · by_cases h : i.val < e
    · let r : Fin e := ⟨i.val, h⟩
      have same : ∀ j : Fin e, i = j.castSucc ↔ r = j := by
        intro j
        simp only [Fin.ext_iff, Fin.coe_castSucc, r]
      simp [same, h, r]
    · have never : ∀ j : Fin e, i ≠ j.castSucc := fun j eq => by rw [eq] at h; exact h j.isLt
      simp [never, h]

private theorem basis_entry (n : K) (i j : Fin e) :
    changeMatrix (nodeMatrix (n : OnePoint K)) e i j = ((X - C n) ^ (j : ℕ)).coeff i := by
  simp [changeMatrix, nodeMatrix, linearForm, sub_eq_add_neg]

private theorem basis_degree (n : K) (j : Fin e) : ((X - C n) ^ (j : ℕ)).degree < (e : WithBot ℕ) := by
  have bound : ((X - C n) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact j.isLt
  exact degree_le_natDegree.trans_lt (by exact_mod_cast bound)

private theorem multiply_column (q : K) (p : K[X]) (hp : p.degree < (e : WithBot ℕ)) (i : ℕ) :
    ∑ r : Fin e, ((X - C q) * X ^ (r : ℕ)).coeff i * p.coeff r = ((X - C q) * p).coeff i := by
  conv_rhs =>
    rw [← p.sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) hp, Finset.mul_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem multiply_origin (q n : K) (e : ℕ) :
    multiply (X - C q) e (e + 1) * changeMatrix (nodeMatrix (n : OnePoint K)) e =
      changeMatrix (nodeMatrix (n : OnePoint K)) (e + 1) * bidiagonal (n - q) e := by
  ext i j
  simp only [Matrix.mul_apply, multiply, basis_entry, bidiagonal, mul_add, mul_ite,
    mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [multiply_column q _ (basis_degree n j)]
  have factor : (X - C q) * (X - C n) ^ (j : ℕ) =
      (X - C n) ^ ((j : ℕ) + 1) + C (n - q) * (X - C n) ^ (j : ℕ) := by
    rw [map_sub, pow_succ]
    ring
  rw [factor, coeff_add, coeff_C_mul, mul_comm (n - q), Fin.val_succ, Fin.coe_castSucc]

theorem evaluate_origin (q : K) (e : ℕ) :
    evaluation (q, 1) (e + 1) * changeMatrix (nodeMatrix (q : OnePoint K)) (e + 1) =
      selectionMatrix K (fun _ : Unit => (0 : Fin (e + 1))) := by
  ext i j
  have eval := eval_eq_sum (p := (X - C q) ^ (j : ℕ)) (x := q)
  rw [← sum_fin _ (by simp) (basis_degree q j)] at eval
  simp only [Matrix.mul_apply, evaluation, one_pow, mul_one, basis_entry, selectionMatrix]
  refine (Eq.trans (b := ((X - C q) ^ (j : ℕ)).eval q) ?_ ?_)
  · rw [eval]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  by_cases h : j = 0
  · simp [h]
  · have nz : j.val ≠ 0 := fun he => h (Fin.ext he)
    simp [h, nz, zero_pow]

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
