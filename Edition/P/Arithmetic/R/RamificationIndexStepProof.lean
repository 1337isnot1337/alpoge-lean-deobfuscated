/- Reading edition
Proves the ramification index step for a finite extension of function fields by evaluating
uniformizers at places lying over a given place.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

theorem ramification_index_step : RamificationIndexStep := by
  intro hM hA hC hR hP k F E _ _ _ _ _ _ _ _ _ _ Q f hf
  have hz := (Q.le_ack_five_factorial_add F).order_uniformizer hP
  have hParamNeZero : (Q.le_ack_five_factorial_add F).uniformizer5 ≠ 0 := (Q.le_ack_five_factorial_add F).uniformizer_ne_zero4 hP
  obtain ⟨z, hzEq⟩ : ∃ z, z = (Q.le_ack_five_factorial_add F).uniformizer5 := ⟨_, rfl⟩
  rw [← hzEq] at hz hParamNeZero
  have hRSubset : ∀ a : F, a ∈ (Q.le_ack_five_factorial_add F).R → algebraMap F E a ∈ Q.R := fun a ha =>
    ValuationSubring.mem_comap.mp ha
  have hValZeroMap : ∀ a : F, a ≠ 0 → (Q.le_ack_five_factorial_add F).order3 a = 0 → Q.order3 (algebraMap F E a) = 0 := by
    intro a ha h0
    have ha' : algebraMap F E a ≠ 0 := (map_ne_zero _).mpr ha
    have h1 : a ∈ (Q.le_ack_five_factorial_add F).R := (hR k F _ a).mpr (Or.inr (by omega))
    have h2 : a⁻¹ ∈ (Q.le_ack_five_factorial_add F).R :=
      (hR k F _ a⁻¹).mpr (Or.inr (by rw [(Q.le_ack_five_factorial_add F).valuation_order_inv hM ha]; omega))
    have g1 := ((hR k E Q _).mp (hRSubset a h1)).resolve_left ha'
    have g2 := ((hR k E Q _).mp (hRSubset _ h2)).resolve_left (by simpa using ha')
    rw [map_inv₀, Q.valuation_order_inv hM ha'] at g2
    omega
  have hValNonneg : 0 ≤ Q.order3 (algebraMap F E z) := by
    have h1 : z ∈ (Q.le_ack_five_factorial_add F).R := (hR k F _ z).mpr (Or.inr (by omega))
    exact ((hR k E Q _).mp (hRSubset z h1)).resolve_left ((map_ne_zero _).mpr hParamNeZero)
  have hfu : f = z ^ ((Q.le_ack_five_factorial_add F).order3 f) * (f * z ^ (-(Q.le_ack_five_factorial_add F).order3 f)) := by
    rw [← mul_assoc, mul_comm (z ^ _) f, mul_assoc, ← zpow_add₀ hParamNeZero, add_neg_cancel, zpow_zero, mul_one]
  have hu0 : f * z ^ (-(Q.le_ack_five_factorial_add F).order3 f) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hParamNeZero)
  have hNormalizedValZero : (Q.le_ack_five_factorial_add F).order3 (f * z ^ (-(Q.le_ack_five_factorial_add F).order3 f)) = 0 := by
    rw [hM k F _ _ _ hf (zpow_ne_zero _ hParamNeZero), (Q.le_ack_five_factorial_add F).order_zpow2 hM hParamNeZero, hz]
    ring
  have hAux := hValZeroMap _ hu0 hNormalizedValZero
  unfold Place5.ramificationIndex
  rw [← hzEq, Int.toNat_of_nonneg hValNonneg]
  conv_lhs => rw [hfu]
  rw [map_mul, map_zpow₀, hM k E Q _ _ (zpow_ne_zero _ ((map_ne_zero _).mpr hParamNeZero)) ((map_ne_zero _).mpr hu0),
    Q.order_zpow2 hM ((map_ne_zero _).mpr hParamNeZero), hAux]
  ring

end ArithmeticCore.ValuedFunctionFields
