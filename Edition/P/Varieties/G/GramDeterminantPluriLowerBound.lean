/- Reading edition
Combines elementary Gram determinant properties with a support criterion for analytic
determinants to prove a plurisubharmonic type lower bound for Gram determinants along
holomorphic families.
-/

import P.Varieties.S.Sl2WeightsAndHiggsCurvature
import P.Varieties.M.MatrixInnerAnalyticAndKernelLemmas
set_option autoImplicit false

open Filter Topology SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties2.OperatorModel
theorem gram_det_pluri_lower_bound : GramDeterminantProperties → AnalyticDeterminantSupport → GramDetPluriLower := by
  intro gp hAux B _ _ _ n r O θ 𝓗 h p Φ t₀ x hT0 m hx pos
  obtain ⟨C, A, Y, C0, -, hY, du, -, ho⟩ := h.frame _ m
  obtain ⟨y, hyMem, sp, e⟩ := (gp _ p fun a => ev (x a (Φ t₀))).2.2.2.2.2 pos
  obtain ⟨K, K0, hK⟩ := hT0.differentiableAt.isBigO_sub.exists_nonneg
  have hNormSq : ∀ β : Fin r → ℂ, normSq2 β = ‖ev β‖ ^ 2 := fun β => (EuclideanSpace.norm_sq_eq (ev β)).symm
  refine hAux p (fun t => Matrix.of fun a b => ⟪ev (Y (Φ t) *ᵥ (y a).ofLp), ev (x b (Φ t))⟫_ℂ) _ t₀ 0 (p * (C * K ^ 3)) (fun a b => ?_) pos ?_ ?_
  · exact (approxLift.analyticAt_sum_mul_comp hT0 (ho _ (hx b).1) fun i => star ((y a).ofLp i)).congr (.of_forall fun t => (approxLift.inner_mulVec_eq_sum_star_conjTranspose _ _ _).symm)
  · refine Eq.trans (congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => ‖M.det‖ ^ 2) (Matrix.ext fun a b => ?_)) e
    exact congrArg (fun u => ⟪ev u, ev (x b (Φ t₀))⟫_ℂ) ((congrArg (· *ᵥ (y a).ofLp) hY).trans (one_mulVec _))
  · filter_upwards [hT0.continuousAt.eventually du, hK.bound] with t d l
    have g := gp _ p fun a => ev (x a (Φ t))
    refine ⟨_, fun a b => (congrArg norm (sub_self _)).trans_le (norm_zero.trans_le (by positivity)),
      approxLift.mul_exp_le_of_bound g.2.1 C0 (norm_nonneg _) l (g.2.2.2.2.1 fun a => ev (Y (Φ t) *ᵥ (y a).ofLp)) fun a => ?_⟩
    have q := d.2.2 (y a).ofLp
    have u : ‖ev (y a).ofLp‖ = 1 := hyMem.1 a
    have z : ‖ev (0 : Fin r → ℂ)‖ = 0 := norm_zero
    rw [approxLift.mulVec_eq_zero_of_mem_span (fun b => (hx b).2 _) (sp.le (Submodule.subset_span ⟨a, rfl⟩)), hNormSq, hNormSq, hNormSq, hNormSq, u, z] at q
    nlinarith [sq_nonneg ‖ev ((θ (Φ t₀) (Φ t - Φ t₀))ᴴ *ᵥ (y a).ofLp)‖]
end ProjectiveVarieties2.OperatorModel
