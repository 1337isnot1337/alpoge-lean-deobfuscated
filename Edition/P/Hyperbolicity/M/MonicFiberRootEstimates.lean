/- Reading edition
Derives polynomial bounds on roots and residuals of specialized monic equations, controls
distinct root separation, and finds a nearby root from a small residual.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialEvaluationGrowthBounds
import P.Hyperbolicity.M.MonicPolynomialRootDistanceEstimates

noncomputable section

open Polynomial

namespace ArithmeticCore.Hyperbolic2.baseData21.BaseComparisonStep.MonicFiberRootEstimates

open ArithmeticCore.Hyperbolic2 ArithmeticCore.Hyperbolic2.baseData21.BaseComparisonStep.MonicRootSeparationBound
open ArithmeticCore.Hyperbolic2.baseData21.PairedPointwiseConditionStep.PolynomialEvalGrowth

variable {n : ℕ} (Z : PeriodRepresentation n)

private theorem eval_params_vars_eq_eval_map (ξ : ComplexVec n) (t : ℂ) :
    evalAt4 Z.eqn (ξ, t) = (Z.eqn.map (MvPolynomial.eval ξ)).eval t :=
  (eval_map _ _).symm

private theorem specialized_eqn_monic (ξ : ComplexVec n) : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _

private theorem specialized_eqn_natDegree (ξ : ComplexVec n) :
    (Z.eqn.map (MvPolynomial.eval ξ)).natDegree = Z.eqn.natDegree := Z.monic.natDegree_map _

private theorem mem_specialized_roots_iff (ξ : ComplexVec n) (t : ℂ) :
    t ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots ↔ evalAt4 Z.eqn (ξ, t) = 0 := by
  rw [mem_roots (specialized_eqn_monic Z ξ).ne_zero, IsRoot.def, eval_params_vars_eq_eval_map]

theorem exists_polynomial_bound_on_fibre_roots : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : ComplexVec n) (t : ℂ),
    evalAt4 Z.eqn (ξ, t) = 0 → ‖t‖ ≤ K * (1 + ‖ξ‖) ^ L := by
  choose c m hc hm using fun i => exists_nonneg_growth_bound_eval (Z.eqn.coeff i)
  have hc0 : 0 ≤ ∑ k ∈ Finset.range Z.eqn.natDegree, c k := Finset.sum_nonneg fun k _ => hc k
  refine ⟨1 + ∑ k ∈ Finset.range Z.eqn.natDegree, c k, ∑ k ∈ Finset.range Z.eqn.natDegree, m k,
    by linarith, fun ξ t ht => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h1 := norm_root_le_one_add_sum_norm_coeff (specialized_eqn_monic Z ξ) ((mem_specialized_roots_iff Z ξ t).2 ht |> fun h =>
    (mem_roots (specialized_eqn_monic Z ξ).ne_zero).1 h)
  rw [specialized_eqn_natDegree Z ξ] at h1
  have hOneLePow : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := one_le_pow₀ hX
  have hsum : ∑ k ∈ Finset.range Z.eqn.natDegree, ‖(Z.eqn.map (MvPolynomial.eval ξ)).coeff k‖ ≤
      (∑ k ∈ Finset.range Z.eqn.natDegree, c k) *
        (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [coeff_map]
    exact (hm k ξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX
      (Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) hk)) (hc k))
  rw [add_mul, one_mul]
  linarith

theorem aux_eval_le_poly_mul_root_distance : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : ComplexVec n) (t t' : ℂ),
    MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0 → evalAt4 Z.eqn (ξ, t) = 0 → evalAt4 Z.eqn (ξ, t') = 0 → t ≠ t' →
      ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖ := by
  obtain ⟨rootConst, Lr, hKr, hRootBound8⟩ := exists_polynomial_bound_on_fibre_roots Z
  obtain ⟨a, b, hab⟩ := Z.hBezout4
  obtain ⟨Cb, degreeExp, hb⟩ := exists_polynomial_growth_bound_eval_two b
  refine ⟨(|Cb| + 1) * (1 + rootConst) ^ degreeExp * (2 * rootConst) ^ (Z.eqn.natDegree - 2),
    degreeExp + Lr * degreeExp + Lr * (Z.eqn.natDegree - 2), by positivity, fun ξ t t' _ ht ht' hClose => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hOneLe56 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ rootConst * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => hRootBound8 ξ u ((mem_specialized_roots_iff Z ξ u).1 hu)
  have hRootBound := norm_derivative_le_root_dist_mul_pow (specialized_eqn_monic Z ξ) hR ((mem_specialized_roots_iff Z ξ t).2 ht)
    ((mem_specialized_roots_iff Z ξ t').2 ht') hClose
  rw [specialized_eqn_natDegree Z ξ] at hRootBound
  have hEvalEq : (b.map (MvPolynomial.eval ξ)).eval t *
      (Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t = MvPolynomial.eval ξ Z.additional_joint_input_proof := by
    have h := congrArg (fun P => (P.map (MvPolynomial.eval ξ)).eval t) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul,
      eval_C, ← derivative_map] at h
    have hq : (Z.eqn.map (MvPolynomial.eval ξ)).eval t = 0 := by rw [← eval_params_vars_eq_eval_map]; exact ht
    rw [hq, mul_zero, zero_add] at h
    exact h
  have h1t : 1 + ‖t‖ ≤ (1 + rootConst) * (1 + ‖ξ‖) ^ Lr := by
    have := hRootBound8 ξ t ht
    rw [add_mul, one_mul]
    linarith
  have hbt : ‖(b.map (MvPolynomial.eval ξ)).eval t‖ ≤
      |Cb| * (1 + ‖ξ‖) ^ degreeExp * ((1 + rootConst) * (1 + ‖ξ‖) ^ Lr) ^ degreeExp := by
    rw [eval_map]
    refine (hb ξ t).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      (pow_le_pow_left₀ (by positivity) h1t degreeExp) (by positivity) (by positivity))
  calc ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖
      = ‖(b.map (MvPolynomial.eval ξ)).eval t‖ *
          ‖(Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t‖ := by rw [← hEvalEq, norm_mul]
    _ ≤ (|Cb| * (1 + ‖ξ‖) ^ degreeExp * ((1 + rootConst) * (1 + ‖ξ‖) ^ Lr) ^ degreeExp) *
          (‖t - t'‖ * (2 * (rootConst * (1 + ‖ξ‖) ^ Lr)) ^ (Z.eqn.natDegree - 2)) :=
        mul_le_mul hbt hRootBound (norm_nonneg _) (by positivity)
    _ = |Cb| * (1 + rootConst) ^ degreeExp * (2 * rootConst) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (degreeExp + Lr * degreeExp + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        simp only [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ (|Cb| + 1) * (1 + rootConst) ^ degreeExp * (2 * rootConst) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (degreeExp + Lr * degreeExp + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        gcongr
        linarith

theorem residual_le_poly_mul_root_distance : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : ComplexVec n) (t s : ℂ),
    evalAt4 Z.eqn (ξ, t) = 0 → ‖s - t‖ ≤ 1 → ‖evalAt4 Z.eqn (ξ, s)‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖s - t‖ := by
  obtain ⟨rootConst, Lr, hKr, hRootBound8⟩ := exists_polynomial_bound_on_fibre_roots Z
  refine ⟨(2 * rootConst + 1) ^ (Z.eqn.natDegree - 1), Lr * (Z.eqn.natDegree - 1), by positivity,
    fun ξ t s ht hst => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hOneLe56 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ rootConst * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => hRootBound8 ξ u ((mem_specialized_roots_iff Z ξ u).1 hu)
  have h := norm_eval_le_dist_mul_pow (specialized_eqn_monic Z ξ) hR ((mem_specialized_roots_iff Z ξ t).2 ht) s
  rw [specialized_eqn_natDegree Z ξ, ← eval_params_vars_eq_eval_map] at h
  have hs : ‖s‖ + rootConst * (1 + ‖ξ‖) ^ Lr ≤ (2 * rootConst + 1) * (1 + ‖ξ‖) ^ Lr := by
    have h1 := norm_sub_norm_le s t
    have h2 := hRootBound8 ξ t ht
    nlinarith
  calc ‖evalAt4 Z.eqn (ξ, s)‖ ≤ ‖s - t‖ * (‖s‖ + rootConst * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := h
    _ ≤ ‖s - t‖ * ((2 * rootConst + 1) * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := by gcongr
    _ = (2 * rootConst + 1) ^ (Z.eqn.natDegree - 1) * (1 + ‖ξ‖) ^ (Lr * (Z.eqn.natDegree - 1)) *
          ‖s - t‖ := by
        simp only [mul_pow, ← pow_mul]; ring

theorem exists_near_root_of_small_residual (ξ : ComplexVec n) (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ‖evalAt4 Z.eqn (ξ, s)‖ < ρ ^ Z.eqn.natDegree) :
    ∃ t, evalAt4 Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < ρ := by
  rw [eval_params_vars_eq_eval_map, ← specialized_eqn_natDegree Z ξ] at hs
  obtain ⟨t, ht, hst⟩ := exists_root_near_of_norm_eval_lt (specialized_eqn_monic Z ξ) hρ hs
  exact ⟨t, (mem_specialized_roots_iff Z ξ t).1 ht, hst⟩

end ArithmeticCore.Hyperbolic2.baseData21.BaseComparisonStep.MonicFiberRootEstimates
