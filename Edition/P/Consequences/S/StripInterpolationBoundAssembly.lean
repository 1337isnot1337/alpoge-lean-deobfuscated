/- Reading edition
Combines a strip interpolation principle and a discriminant height bound to bound a
periodic two-variable analytic function near the real axis from its small values on a
sample grid.
-/

module
public import P.Consequences.W.WeierstrassAuxiliaryTaylorBounds

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality

open Real

private lemma norm_sample_point_le_one {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) (n j : ℕ) :
    ‖(r : ℂ) * Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ ≤ 1 := by
  have h : ‖Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ = 1 := by
    rw [Complex.norm_exp]
    have : (2 * π * Complex.I * (j : ℕ) / n : ℂ).re = 0 := by
      simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
    rw [this, Real.exp_zero]
  rw [norm_mul, h, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  linarith

theorem strip_interpolation_assembly : StripInterpolationAssembly := by
  intro hRelation24 hDiscr3 Φ Y M ε r n₁ n₂ hn₁ hY hn₂ hr0 hr hMem43 hYBound26 hCurveAux hPBound9 t s ht hs
  have hN1Ge2 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁.pos
  have htY : |t.im| ≤ Y := by
    refine ht.trans (le_trans ?_ hY)
    rw [div_le_one (by linarith)]
    exact hN1Ge2
  refine hDiscr3 (Φ t) r M _ n₂ hn₂ hr0 hr (hYBound26 t htY) (fun s hs => (hCurveAux t s htY hs).2) ?_ s hs
  intro j hj
  have hsj := norm_sample_point_le_one hr0 hr n₂ j
  exact hRelation24 (fun t => Φ t _) Y M ε n₁ hn₁ hY (hMem43 _ hsj) (fun t ht => hCurveAux t _ ht hsj)
    (fun i hi => hPBound9 i hi j hj) t ht

end ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality
