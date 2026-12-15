import RationalAbc.LocalEstimate.SectionHasse

/-!
# Columns of the cleared derivative

Affine specialization of P.M90125:46–118, allowing the larger output
length e+jk. At an input node the local matrix is lower triangular.
At the query q, evaluation of the transformed polynomial extracts
the j-th Taylor coefficient multiplied by ∏ v, (q − b v)^j.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open Polynomial LinearSystems
open Preliminary.Exchange.ProjectiveInterpolation
open JetSteps GapFrame

variable {K : Type} [Field K] {k e : ℕ}

/-- The matrix of the transformation on scalar polynomial coefficients. -/
def clearedRows (b : Fin k → K) (j e : ℕ) : Matrix (Fin (e + j * k)) (Fin e) K :=
  fun r i => (clearHasse b j (X ^ (i : ℕ))).coeff r

private theorem linear_column (L : K[X] →ₗ[K] K[X]) (p : K[X]) (hp : p.natDegree < e) (r : ℕ) :
    ∑ i : Fin e, (L (X ^ (i : ℕ))).coeff r * p.coeff i = (L p).coeff r := by
  have low : p.degree < (e : WithBot ℕ) := degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_rhs =>
    rw [← p.sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) low, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, mul_comm]

private theorem taylor_entry (n : ℤ) (i j : Fin e) :
    localMatrix K n e i j = (taylor (n : K) (X ^ (j : ℕ))).coeff i := by
  rw [localMatrix, origin_inverse, Matrix.map_apply, origin, neg_neg, ← Polynomial.coeff_map]
  simp [taylor_X_pow]

private theorem translated_column (b : Fin k → K) (n : K) (j : ℕ)
    (r : Fin (e + j * k)) (i : Fin e) :
    (clearedRows b j e * changeMatrix (nodeMatrix (n : OnePoint K)) e) r i =
      (clearHasse b j ((X - C n) ^ (i : ℕ))).coeff r := by
  have entry (a : Fin e) : changeMatrix (nodeMatrix (n : OnePoint K)) e a i =
      ((X - C n) ^ (i : ℕ)).coeff a := by
    simp [changeMatrix, nodeMatrix, linearForm, sub_eq_add_neg]
  have low : ((X - C n) ^ (i : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact i.isLt
  simp only [Matrix.mul_apply, clearedRows, entry]
  exact linear_column _ _ low _

/-- The cleared map is lower triangular in the local basis at node N v. -/
theorem triangular_entry (N : Fin k → ℤ) (v : Fin k) (j : ℕ)
    (r : Fin (e + j * k)) (i : Fin e) (small : (r : ℕ) < i) :
    (localMatrix K (N v) (e + j * k) *
      (clearedRows (fun a => (N a : K)) j e *
        changeMatrix (nodeMatrix ((N v : K) : OnePoint K)) e)) r i = 0 := by
  have low : ((X - C (N v : K)) ^ (i : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact i.isLt
  rw [Matrix.mul_apply]
  simp only [taylor_entry, translated_column]
  rw [linear_column _ _ (clearHasse_degree _ j low)]
  exact clearHasse_zero (fun a => (N a : K)) v j _ _ small

theorem evaluate_cleared (b : Fin k → K) (q : ℤ) (j : Fin e) :
    evaluation ((q : K), 1) (e + j.val * k) * clearedRows b j.val e =
      (halfModulus b (fun _ => j.val)).eval (q : K) •
        (selectionMatrix K (fun _ : Unit => j) * localMatrix K q e) := by
  ext u i
  let p := clearHasse b j.val (X ^ (i : ℕ))
  have low : p.degree < ((e + j.val * k : ℕ) : WithBot ℕ) := by
    have h := clearHasse_degree b j.val (p := X ^ (i : ℕ)) (e := e) (by simpa using i.isLt)
    exact degree_le_natDegree.trans_lt (by exact_mod_cast h)
  have eval := eval_eq_sum (p := p) (x := (q : K))
  rw [← sum_fin _ (by simp) low] at eval
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply]
  refine Eq.trans (b := p.eval (q : K)) ?_ ?_
  · rw [eval]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [evaluation, one_pow, mul_one, clearedRows, p, mul_comm]
  · rw [Finset.sum_eq_single j (fun a _ h => by simp [selectionMatrix, h]) (by simp)]
    simp only [selectionMatrix, ite_true, one_mul, taylor_entry, taylor_coeff, p,
      clearHasse_apply, eval_mul, smul_eq_mul]

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
