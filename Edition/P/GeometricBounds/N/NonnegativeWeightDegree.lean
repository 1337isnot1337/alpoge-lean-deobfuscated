/- Reading edition
Proves that a weight satisfying the bounded independent derivations condition on a finite
curve cover has nonnegative degree, with supporting nonvanishing-combination and
Cauchy–Schwarz estimates.
-/

import P.GeometricBounds.W.WeightDegreeAlgebra
import P.GeometricBounds.L.LogNormRegularFunctionDegree

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CurveDegree
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {C : BranchedDomain X 1}

omit [TopologicalSpace X] in
theorem exists_linear_combination_ne_zero_on {r : ℕ} (W : Fin r → X → ℂ) {F : Set X} (hF : F.Finite)
    (hW : ∀ x ∈ F, 0 < exists_lattice_matrix_factorization W x) : ∃ c : Fin r → ℂ, ∀ x ∈ F, ∑ j, c j * W j x ≠ 0 := by
  have := hF.to_subtype
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun (x : F) (j : Fin r) => W j x)
    fun x hx => (hW x x.2).ne' ((sum_norm_sq_eq_zero_iff _).2 hx)
  refine ⟨fun j => l fun i => if j = i then 1 else 0, fun x hx => ?_⟩
  have h := hl ⟨x, hx⟩
  rw [LinearMap.pi_apply_eq_sum_univ] at h
  simpa only [smul_eq_mul, mul_comm] using h

private theorem norm_sq_sum_mul_le {r : ℕ} (c v : Fin r → ℂ) : ‖∑ j, c j * v j‖ ^ 2 ≤ normSq2 c * normSq2 v := by
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖c j‖) fun j => ‖v j‖)
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (by simp only [norm_mul])) 2

theorem degree_nonneg_of_bounded_derivations (sh : BranchedDomainBasicProperties) (polynomialGrowth2 : RegularFunctionFacts) (hC : C.IsFiniteCover) {B : X → ℝ} (hB : C.IsLogSumOfSquares B)
    {δ : ℝ} (h : C.HasLogarithmicFiberSumGrowth B δ) : 0 ≤ δ := by
  obtain ⟨r, W, hW, hB⟩ := hB
  obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero_of_ne_zero hC.1
  rw [← CurveData3.const_apply_zero_eq ξ] at hξ
  obtain ⟨c, hc⟩ := exists_linear_combination_ne_zero_on W (hC.2.2.2 fun _ => ξ 0) fun x hx => (hB x hx.1).1
  have hw : C.IsRegularFunction fun x => ∑ j, c j * W j x :=
    regular_finset_sum fun j _ => regular_mul2 (regular_const _) (hW j)
  obtain ⟨hW2, hT⟩ := log_norm_sq_regular_has_degree_zero sh polynomialGrowth2 hC hw hξ hc
  refine degree_le_of_pointwise_le sh hC hW2 h hT (c := Real.log (1 + normSq2 c)) fun z hz x hx => ?_
  have hSumNe : ∑ j, c j * W j x ≠ 0 := fun h0 => hz ⟨x, hx, h0⟩
  obtain ⟨hpos, hEq⟩ := hB x hx.1
  rw [hEq, ← Real.log_mul hpos.ne' (one_add_sum_norm_sq_pos c).ne']
  refine Real.log_le_log (pow_pos (norm_pos_iff.2 hSumNe) 2) ((norm_sq_sum_mul_le c _).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hpos.le

end ArithmeticCore.MilnorWood2.ChartCover2.CurveDegree
