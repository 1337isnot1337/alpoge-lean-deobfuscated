/- Reading edition
Combines box estimates, bounded-fibre estimates, point bounds and an off-diagonal height
bound into a uniform bound. The proof runs over specializations of function-field data
indexed by an ultrafilter.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.F.FrameAndSpecializationLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem main_theorem5 : ControlledApproxOfFrameTransfer := by
  intro contextData sp polyOfCoeffs en heightBoundOffdiag downStep I U' k₀ _ _ _ φ κ _ a hφ halg U F₀ K _ _ _ _ _ _ Φ X₀ X g n₀ n₁ N L z s b e hU hl hX hf
  subst hU
  obtain ⟨σ, hσ⟩ := sp.slot_optional_label_card_le _ _ k₀ F₀ Qbar _ _ _ hl
  obtain ⟨M, Q, hQ⟩ := en k₀ F₀ X₀ s b hf.branch L
  obtain ⟨C, hC⟩ := contextData.clear I U k₀ φ κ a hφ halg ⊤ _ ((contextData.mon k₀ ⊤).prod ℕ (auxiliaryWeights n₀ n₁) _ fun w _ =>
    (contextData.mat k₀ (Fin M) ⊤ _ (fun τ => (evaluationMatrix3 Q (e w)).map τ.φ) _ (fun i j => (contextData.alg k₀ ⊤).atom _ trivial)
      ((heightBoundOffdiag k₀ ⊤).1 s M w b (fun j => (Q j).val X₀.x) (fun _ => trivial) fun _ => trivial)).2.1)
  refine ⟨C, ?_⟩
  filter_upwards [hC, downStep _ _ k₀ F₀ Qbar _ _ _ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf, eventually_range_points_eq sp hl hσ hX hQ,
    eventually_eval_coordinate_map hσ hX Q, (eventually_all_finset (auxiliaryWeights n₀ n₁)).mpr fun w _ => eventually_extension_map hσ Q (e w)]
    with i h1 h2 h3 h4 h5 F _ _ _ hF
  obtain ⟨m, m1, hRhoInvMulRho, hBasisSpec⟩ := h1 F hF
  refine ⟨m, m1, hRhoInvMulRho, fun v hvMem hu w hw => ⟨(h2.basis w hw).1.2, fun c => ?_⟩⟩
  have branchPoly (w : ℕ) (hw : w ∈ auxiliaryWeights n₀ n₁) := polyOfCoeffs Qbar (K i) (X i) s _ h2.branch L w M _ _ _
    (by have := mem_weights_bounds hf.low.2.1 hf.low.2.2 hw; omega)
    (h2.vanishing_weights.1.mono (mem_weights_bounds hf.low.2.1 hf.low.2.2 hw).2) h3 (IsSectionBasis.mem_of_inputs (h2.basis w hw).1)
  simp only [h4] at branchPoly
  have pos (w : ℕ) (hw : w ∈ auxiliaryWeights n₀ n₁) (j) :
      0 < wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w j := by
    obtain ⟨c, h, h'⟩ := ((branchPoly w hw).2.2 v).1 j
    exact h' ▸ v.pos h
  have hm : 0 < v m := v.pos (Nat.cast_ne_zero.mpr m1)
  have one (w : ℕ) (hw : w ∈ auxiliaryWeights n₀ n₁) :=
    ((contextData.augmentedJacobian4 Qbar (Fin M) _ ((evaluationMatrix3 Q (e w)).map (φ i))).2 v _ fun j => (pos w hw j).le).2.2
  have le : distortionFactor v ((evaluationMatrix3 Q (e w)).map (φ i)) (wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w) ≤
      Real.exp (-Real.log (v m)) := by
    rw [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hm.le) (hBasisSpec v hvMem)
    rw [← Finset.mul_prod_erase _ _ hw]
    exact le_mul_of_one_le_right (zero_le_one.trans (one w hw).1)
      (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun w' hw' =>
        (one w' (Finset.mem_of_mem_erase hw')).1)
  obtain ⟨p1, -, p2⟩ := branchPoly w hw
  rw [h5 w hw] at p1 p2
  obtain ⟨d1, d2⟩ := (contextData.coeff_bounds Qbar (Fin M) _ v _ _ hvMem fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    ((one w hw).2.2 (p1 (h2.basis w hw).1.1) (pos w hw)) c
  rw [(p2 v).2 hvMem hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos w hw j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
