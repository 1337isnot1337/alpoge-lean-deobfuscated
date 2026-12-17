/- Reading edition
Bounds `formHeight2 ![P.eval (k : K)]` by the coefficient form height plus
`e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1)`, where `e` bounds the degree.
Warning: `formHeight2` is a shared name for the absolute log projective height.
-/

module
public import P.Roth.E.ExponentialZeroHeightBoundParameters
public import P.Roth.I.IntegerLinearCombinationHeight
public import P.Roth.B.BasicHeightLowerBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem polynomial_eval_int_height_le : IntegerEvalHeightBound := by
  intro K _ _ e P hP k
  set x : Fin (e + 1) → ℤ := fun j => k ^ (j : ℕ) with hx
  have hx0 : x ≠ 0 := fun h => by simpa [hx] using congrFun h 0
  have hsum : P.eval (k : K) = ∑ j : Fin (e + 1), P.coeff j * ((x j : ℤ) : K) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp only [hx, Int.cast_pow]
    exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * (k : K) ^ i) (e + 1)).symm
  have hFormHeightLe : formHeight2 ![P.eval (k : K)] ≤
      formHeight2 (fun j : Fin (e + 1) => P.coeff j) + Real.log (((e + 1 : ℕ) : ℝ) * intSupNorm x) := by
    rw [hsum]
    exact form_height_int_linear_comb_le K (e + 1) _ x hx0
  have hk : 0 ≤ |(k : ℝ)| := abs_nonneg _
  have hsup : intSupNorm x ≤ (|(k : ℝ)| + 1) ^ e := by
    unfold intSupNorm
    refine ciSup_le fun j => ?_
    simp only [hx, Int.cast_pow, abs_pow]
    calc |(k : ℝ)| ^ (j : ℕ) ≤ (|(k : ℝ)| + 1) ^ (j : ℕ) := pow_le_pow_left₀ hk (by linarith) _
      _ ≤ (|(k : ℝ)| + 1) ^ e := pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp j.isLt)
  have hSupNormGe : 1 ≤ intSupNorm x := one_le_intHeight_of_ne_zero x hx0
  have hLogLe : Real.log (((e + 1 : ℕ) : ℝ) * intSupNorm x) ≤
      e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1) := by
    have he : (0 : ℝ) < ((e + 1 : ℕ) : ℝ) := by positivity
    have h1 : Real.log (intSupNorm x) ≤ Real.log ((|(k : ℝ)| + 1) ^ e) :=
      Real.log_le_log (by linarith) hsup
    rw [Real.log_pow] at h1
    rw [Real.log_mul he.ne' (by linarith)]
    push_cast
    linarith
  linarith

end ArithmeticCore.Roth2.Subspace2
