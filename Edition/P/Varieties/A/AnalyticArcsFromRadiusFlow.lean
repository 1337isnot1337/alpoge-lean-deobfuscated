/- Reading edition
Shows that a polynomial radius flow criterion for derivations on smooth hypersurfaces
yields, through every complex point of a finitely generated algebra, an analytic arc whose
derivative follows prescribed derivation directions.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.C.ComplexBaseChangeOfDerivations

set_option autoImplicit false

open TensorProduct

namespace ProjectiveVarieties2

theorem analytic_arc_of_radius_flow : SmoothHypersurfaces2.PolynomialRadiusDerivationFlow → AnalyticArcThroughPoint := by
  intro hF p k A _ _ _ _ _ δ φ v
  obtain ⟨t, ht⟩ := TensorModel.exists_finset_adjoin_tensor_eq_top k A
  obtain ⟨c, B, hB, h⟩ := hF ℂ (ℂ ⊗[k] A) t (fun z => (z : ℂ ⊗[k] A)) (∑ i, v i • TensorModel.quarterMin (δ i))
    (by convert ht using 2; ext z; simp)
  set R : ℝ := 1 + ∑ i : t, ‖TensorModel.point2 φ (i : ℂ ⊗[k] A)‖ with hRDef
  have hs0 : 0 ≤ ∑ i : t, ‖TensorModel.point2 φ (i : ℂ ⊗[k] A)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 1 ≤ R := le_add_of_nonneg_right hs0
  have hy : ∀ i : t, ‖TensorModel.point2 φ (i : ℂ ⊗[k] A)‖ ≤ R := fun i =>
    le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun j : t => ‖TensorModel.point2 φ (j : ℂ ⊗[k] A)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
  obtain ⟨Φ', h0, hs⟩ := h (TensorModel.point2 φ) R hR hy
  have hr : 0 < (B * R ^ c)⁻¹ := inv_pos.mpr (mul_pos hB (pow_pos (by linarith) c))
  refine ⟨(B * R ^ c)⁻¹, fun y => ((Φ' (y 0)).restrictScalars k).comp Algebra.TensorProduct.includeRight,
    hr, ?_, ?_⟩
  · ext x
    simp [h0, TensorModel.point_to_model_tmul]
  · intro x
    have hg : ∀ s ∈ Metric.ball (0 : ℂ) (B * R ^ c)⁻¹,
        HasDerivAt (fun t => Φ' t (1 ⊗ₜ x)) (Φ' s ((∑ i, v i • TensorModel.quarterMin (δ i)) (1 ⊗ₜ x))) s :=
      fun s hs' => (hs s hs').1 _
    obtain ⟨ha, hd⟩ := TensorModel.analyticOnNhd_and_fderiv_of_hasDerivAt hg hr
    refine ⟨ha, hd.trans ?_⟩
    rw [h0]
    exact TensorModel.eval_sum_smul_baseChange_derivation δ v φ x

end ProjectiveVarieties2
