/- Reading edition
Proves the local implication statement by combining projective vanishing order
multiplicativity with local data from the standing context and a standard input at each
place.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem local_implication_holds : MapsIntoLevelsStep := by
  intro cl hK hMult hL k F _ _ _ _ X i s hs
  have hM := cl.existence3
  have hloc := (hK k F X).1
  have first : ∀ (P : Place5 k F) (e e' : ℤ), s ∈ box (orderFiltration P e) (orderFiltration P e') →
      P.OrderAtLeast3 (e + e' - i * X.K P) (jetMap X.D i s) := by
    intro P e e' hLocEq3
    obtain ⟨z, hz⟩ := cl.valNeZero k F P
    have hzNe : z ≠ 0 := fun h => by
      rw [h, Place5.valuation_order_zero] at hz
      exact zero_ne_one hz
    obtain ⟨hDz, hKP⟩ := X.canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 P hz
    obtain ⟨tensorWit, heq⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs
    have hPowProp : ∀ n : ℤ, P.OrderAtLeast3 (-n) (z ^ (-n)) := fun n => Or.inr (by rw [P.order_zpow2 hM hzNe, hz]; simp)
    have hMemBox : ((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s ∈ box (orderFiltration P 0) (orderFiltration P 0) := by
      refine tmul_mul_mem_box (fun f hf => ?_) (fun f hf => ?_) hLocEq3
      · rw [hloc] at hf ⊢
        simpa using P.bounded_mul67 hM (hPowProp e) hf
      · rw [hloc] at hf ⊢
        simpa using P.bounded_mul67 hM (hPowProp e') hf
    have hreg : P.OrderAtLeast3 0 (jetMap ((X.D z)⁻¹ • X.D) i (((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s)) := by
      refine box_induction_on (p := fun t => P.OrderAtLeast3 0 (jetMap ((X.D z)⁻¹ • X.D) i t)) (fun f hf g hg => ?_)
        (fun a b ha hb => ?_) hMemBox
      · rw [castIntegralMatrix_tmul]
        rw [hloc] at hf hg
        simpa using P.bounded_mul67 hM hf (((hMult k F X P z hz).2 g hg).1 i)
      · rw [map_add]
        exact cl.dualSpan k F P 0 _ _ ha hb
    rw [heq] at hreg
    by_cases hg0 : jetMap X.D i s = 0
    · rw [hg0]
      exact P.upperTail_zero2 _
    · refine Or.inr ?_
      have hw0 : (X.D z)⁻¹ ≠ 0 := inv_ne_zero hDz
      have h2 : z ^ (-e) * z ^ (-e') ≠ 0 := mul_ne_zero (zpow_ne_zero _ hzNe) (zpow_ne_zero _ hzNe)
      have h3 : z ^ (-e) * z ^ (-e') * (X.D z)⁻¹ ^ i ≠ 0 := mul_ne_zero h2 (pow_ne_zero _ hw0)
      have hRegular := (P.upperTail_iff_of_ne_zero (mul_ne_zero h3 hg0)).1 hreg
      rw [hM k F P _ _ h3 hg0, hM k F P _ _ h2 (pow_ne_zero _ hw0),
        hM k F P _ _ (zpow_ne_zero _ hzNe) (zpow_ne_zero _ hzNe), P.order_zpow2 hM hzNe, P.order_zpow2 hM hzNe,
        P.order_pow18 hM hw0, P.valuation_order_inv hM hDz, hz] at hRegular
      rw [hKP]
      linarith
  refine ⟨first, fun E E' hLocEq3 => ?_⟩
  rw [cl.spaceMono]
  intro P
  have hLE := ((hK k F X).2 E).1
  have hKBound := ((hK k F X).2 E').1
  have hb : s ∈ box (orderFiltration P (-E P)) (orderFiltration P (-E' P)) :=
    box_mono (by rw [hLE]; exact iInf_le _ P) (by rw [hKBound]; exact iInf_le _ P) hLocEq3
  refine P.bounded_mono232 (le_of_eq ?_) (first P _ _ hb)
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

end ArithmeticCore.ValuedFunctionFields.riemannRoch
