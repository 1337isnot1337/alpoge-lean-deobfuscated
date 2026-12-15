/- Reading edition
Combines differential and chain rule hypotheses with a local representation of regularity
to establish the required iterated regularity statement.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

theorem iterated_regularity_of_chain_rule : JacobianExpansionStep := by
  intro hdiff hchain L K _ _ _ _ E p m τ g S hτ hreg
  obtain ⟨t, c, z, hc, hz, hω⟩ := hreg
  choose j hChain17 hjm using fun a e => hchain L K E p τ (z a e) hτ
  obtain ⟨hDOnePos, hD0⟩ := (hdiff L E p).1 τ hτ.1
  obtain ⟨ev, hEval⟩ := (hdiff L E p).2.2 m hDOnePos
  have hDetOne : jacobianDet7 hDOnePos τ = 1 := by
    unfold jacobianDet7
    rw [show (Matrix.of fun a i => hDOnePos a (τ i)) = 1 from by
      ext a i; simp [hD0, Matrix.one_apply]]
    exact Matrix.det_one
  have hT : ev (PiTensorProduct.tprod E fun _ : Fin m => wedgeD2 L p τ) = 1 := by
    rw [hEval (fun _ => τ)]; simp [hDetOne]
  have hza : ∀ a, ev (PiTensorProduct.tprod E fun e => wedgeD2 L p (z a e)) = ∏ e, j a e := by
    intro a
    rw [show (fun e => wedgeD2 L p (z a e)) = fun e => j a e • wedgeD2 L p τ from funext (hChain17 a),
      MultilinearMap.map_smul_univ, map_smul, hT, smul_eq_mul, mul_one]
  have key : g = ∑ a, c a * ∏ e, j a e := by
    have h := congrArg ev hω
    simp only [scaledWedgePower, map_smul, map_sum, hT, hza, smul_eq_mul, mul_one] at h
    exact h
  refine ⟨t, c, z, hc, hz, fun D => ?_⟩
  have hKeyCoe := congrArg (fun x : E => (x : K)) key
  simp only [IntermediateField.coe_sum, IntermediateField.coe_mul,
    IntermediateField.coe_prod] at hKeyCoe
  simp only [hjm, Finset.prod_mul_distrib]
  rw [hKeyCoe, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end ArithmeticCore.PluriformRegularity
