/- Reading edition
Bounds complex roots using polynomial degree and coefficient heights, deduces nonvanishing
beyond that bound and estimates heights of specialized torus eliminants.
-/

import P.Roth.P.PolynomialRootLowerBoundFromHeight
import P.Roth.B.BivariateCharPolyHeightBound
import P.Roth.T.TorusMinimumEliminationPolynomial
import P.Roth.L.LaurentReductionCoefficientHeights

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

theorem norm_root_le_of_coeff_height_le {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {q : K[X]} {h : ℕ} (hq : q ≠ 0) (hh : ∀ i, scalarHeight (q.coeff i) ≤ h) {y : ℂ}
    (hy : (q.map σ).eval y = 0) :
    ‖y‖ ≤ ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) := by
  have hG : (1 : ℝ) ≤ ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) q.natDegree])
      (one_le_pow₀ (by norm_num))
  by_cases hy1 : ‖y‖ ≤ 1
  · exact hy1.trans hG
  have hy0 : y ≠ 0 := fun h0 => hy1 (by simp [h0])
  letI : Invertible y := invertibleOfNonzero hy0
  have hr : q.reverse ≠ 0 := mt reverse_eq_zero.1 hq
  have hRevHeight : ∀ i, scalarHeight (q.reverse.coeff i) ≤ h := fun i => by
    rw [coeff_reverse]
    exact hh _
  have hRevRoot : (q.reverse.map σ).eval y⁻¹ = 0 := by
    rw [eval_map]
    have h1 := (eval₂_reverse_eq_zero_iff σ y q).2 (by rwa [eval_map] at hy)
    simpa [invOf_eq_inv] using h1
  have hb := root_norm_lower_bound_of_height K σ q.reverse h hr hRevHeight y⁻¹ (inv_ne_zero hy0) hRevRoot
  have hpos : 0 < ((q.reverse.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) := by
    positivity
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
  rw [norm_inv, one_div, inv_le_inv₀ hpos hy'] at hb
  have hRevDeg : (q.reverse.natDegree : ℝ) + 1 ≤ (q.natDegree : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (reverse_natDegree_le q) 1
  calc ‖y‖ ≤ _ := hb
    _ ≤ _ := by gcongr

theorem eval_ne_zero_of_root_bound_lt {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {q : K[X]} {h : ℕ} (hq : q ≠ 0) (hh : ∀ i, scalarHeight (q.coeff i) ≤ h) {x : ℝ}
    (hx : ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) < x) :
    q.eval₂ σ (x : ℂ) ≠ 0 := by
  intro h0
  have h1 := norm_root_le_of_coeff_height_le σ hq hh (y := (x : ℂ)) (by rwa [eval_map])
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [le_abs_self x]

theorem torus_eliminant_eval_height_le {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D₀ h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (j : K)
    (hc : ∀ i, scalarHeight ((c i).eval j) ≤ h) :
    scalarHeight ((torusEliminationPolynomial D₀ c e).eval j) ≤
      determinantHeightBound ((2 * exponentRange s D₀) ^ s) (monomialCountBound s D₀) (coeffHeightBound s m D₀ h) := by
  rw [eval_torus_elimination_polynomial]
  have hH := (charPoly_height_bound_holds K (Fin s → Fin (2 * exponentRange s D₀)) (monomialCountBound s D₀)
    (coeffHeightBound s m D₀ h) (laurentReductionMatrix D₀ (fun i => (c i).eval j) e)
    (reduction_matrix_nat_degree_le D₀ _ e) (reduction_matrix_coeff_height_le D₀ h _ e he hc)).1
  have hcard : Fintype.card (Fin s → Fin (2 * exponentRange s D₀)) = (2 * exponentRange s D₀) ^ s := by simp
  rw [hcard] at hH
  exact hH _ _

end ArithmeticCore.Roth2.Positivity2
