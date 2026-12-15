/- Reading edition
Establishes the scaled integrality transitivity statement by repackaging an orthogonal sl2
frame hypothesis at a domain point and combining it with permutation expansions.
-/

import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : Datum2} {y b : Vec2 D.n ℝ} {w : Vec2 D.n ℂ}

theorem scaled_integrality_transitivity_holds : N.scaledIntegralityTransitivity := fun D ι _ e t y h o' ho => by
  have p := mem_periods_of_mem_domain h
  have o : Package D.L y e := ⟨o'.stabilizer_proj_eq_of_cond_indep, o'.combined_hypotheses, o'.sl2⟩
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 p) ((diagonal_sum_anti_fixed (e := e) p fun i => Real.log (t i)).sym p)
  have a := o.map_mem2 p _ c Real.exp
  have q := complexAdjoint_eigen_combo (anti_fixed_after_exp p (diagonal_sum_anti_fixed p _) (diagonal_sum_anti_fixed p fun i => -(t i - 1)) (o.logHeight2 p (fun i => Real.log (t i)) _))
  have m := exp_ad_mem_hermitianDomain (diagonalEqualizer D.L y e fun i => Real.log (t i)) h
  simp only [← (ex_eq_exp_value c).1, Real.exp_neg, Real.exp_log (ho _), Real.exp_zero, one_smul] at a
  have a' : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • N.exceptionRateNNReal D y *ᵥ e i) = exp (ad D.L ℝ (diagonalEqualizer D.L y e fun i => Real.log (t i))) *ᵥ y := by
    rw [a, hyPos, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.exceptionRateNNReal D y = twistMatrix D.L y from rfl]; module)
  have n1 : ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ y = -diagonalEqualizer D.L y e fun i => -(t i - 1) := by
    rw [ad_sum, sum_mulVec, diagonalEqualizer, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := o.combined_hypotheses i
    rw [ad_mul_vec_antisymm, mulVec_sub, mulVec_sum, sum_eq_single i (fun j _ d => by rw [mulVec_add, (o.stabilizer_proj_eq_of_cond_indep i j).1, (o.stabilizer_proj_eq_of_cond_indep i j).2 d.symm, add_zero])
      (by simp), mulVec_add, (o.stabilizer_proj_eq_of_cond_indep i i).1, zero_add, neg_eq_zero, sub_eq_zero] at this
    rw [ad_smul, smul_mulVec, this, realPeriodCoords]; module
  have hCongr := congrArg (complexifyLinear _) (show exp (ad D.L ℝ (diagonalEqualizer D.L y e fun i => Real.log (t i))) *ᵥ y - y + (2 : ℝ)⁻¹ •
      ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ -(diagonalEqualizer D.L y e fun i => -(t i - 1)) =
      ad D.L ℝ (exp (ad D.L ℝ (diagonalEqualizer D.L y e fun i => Real.log (t i))) *ᵥ y) *ᵥ diagonalEqualizer D.L y e fun i => -(t i - 1) by
    nth_rw 1 [← a']
    rw [mulVec_neg, ← ad_mul_vec_antisymm, ad_mul_vec_antisymm (exp _ *ᵥ y), a, add_sub_cancel_left]
    simp only [mulVec_add, mulVec_sum, mulVec_smul, o.ad_diagonal_mulVec_basis, o.basisThreePointLimit p, o.projective_height_properties p, zero_smul, zero_add, smul_sum, ← sum_add_distrib,
      ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show N.exceptionRateNNReal D y = twistMatrix D.L y from rfl]
    linear_combination (norm := module) mul_inv_cancel₀ (ho i).ne' • twistMatrix D.L y *ᵥ e i)
  rw [a']
  refine ⟨m, ?_⟩
  convert (projectors_on_I_eigen q).2 <;>
  · rw [Datum2.e2, ad_smul, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_pow, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec,
      one_mulVec, ← Datum2.complexAdjoint, complexAdjoint_complexify, complexAdjoint_complexify, n1, I_sq]
    simp only [complexify_eq_linear, ← hCongr, map_add, map_sub, map_smul, map_neg, ← Complex.coe_smul]
    push_cast
    module

end PureShimura2.L
