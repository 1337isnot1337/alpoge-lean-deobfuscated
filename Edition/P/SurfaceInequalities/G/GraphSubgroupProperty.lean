/- Reading edition
Establishes a conditional property for each index by forming a graph subgroup from the
input's form data and combining it with the saturation fact.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem graph_subgroup_property : DerivativeIdealStep := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have hForm := T.point_bound_inputs.form.realize L Ω F t₀ hB X b S M hM β 1
  have hLoc := T.loc.cover2 L Ω F t₀ hB X b
  have differentialNorm : ∀ i a, M.differentialNorm X 1 i (X.D a) ≤ M.v i a := fun i a => by
    rw [GaussianRayAgreement.differentialNorm, zpow_one]
    exact (hLoc.1 _ _ (hLoc.2 S M.toReductionData5 hM.toIsReductionModel i).1).2 a
  simp only [zpow_one] at hForm
  have h1 : ∀ a ∈ M.ring hC β, M.gen X β * X.D a ∈ M.ring hC β := fun a h => by
    refine ⟨fun x hx => ?_, by rw [mul_comm, (hForm _).1]; exact (differentialNorm _ a).trans h.2.1,
      by rw [mul_comm, (hForm _).2.1]; exact (differentialNorm _ a).trans h.2.2⟩
    obtain ⟨-, -, -, -, c1, c2, -, -, hFormBound, -⟩ := T.point_bound_inputs.concentrationData Ω F X x _ (x.order_uniformizer hC.valNeZero)
    have := (hFormBound 1 0 (X.D a)).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2]
      rcases (show l + 1 = 0 ∨ l + 1 < 0 by omega) with h' | h'
      · simp [h']
      · rw [(c1 0 a).mp (h.1 x hx) _ h', mul_zero])
    simpa using x.bounded_mul67 hC.existence3 (.inr ((T.loc.coneGenerators L Ω F t₀ hB X b S M hM β).1 x hx).ge) this
  refine fun a h => ⟨h1 a h, fun hn => ?_⟩
  obtain ⟨e, -, u, hu, v, hVProp, rfl⟩ := (T.loc.split L Ω F t₀ hB X b S M hM β).2 a h
  have g1 : ∀ γ ∈ S.nodeSupport2, M.gen X γ * X.D (M.par γ) = M.par γ := fun γ h => by
    have := (T.invertible2 L Ω F t₀ hB X b S M hM).1.1.ne γ
    rw [Pi.inv_apply, GaussianRayAgreement.gen, if_pos h] at this
    rw [GaussianRayAgreement.gen, if_pos h, div_mul_cancel₀ _ fun h' => this (by simp [h'])]
  have g2 := g1 _ (S.swap_mem_branches_iff.mpr hn)
  rw [(T.loc.jetData L Ω F t₀ hB X b S M hM β hn).1] at g2
  refine ⟨_, add_mem (h1 u hu) hu, _, sub_mem (h1 v hVProp) hVProp, ?_⟩
  simp only [map_add, X.D.map_algebraMap, X.D.leibniz, smul_eq_mul]
  linear_combination u * g1 β hn - v * g2

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
