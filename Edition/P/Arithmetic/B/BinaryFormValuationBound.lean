/- Reading edition
Proves a valuation bound for binary forms at skeleton nodes of reduction models. It
combines coordinate cover data, denominator clearing and diagonal unit invariance.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem bounded_factor_of_one_criterion : BoundedFactorOfInputs := by
  intro G hFirstInput hCAux hKeyIneq hU L Ω F _ _ _ _ _ _ t hB X b S M hM β a ha
  have hC := G.saturated_of_lift_base
  have hR := G.degreeSub.mean L Ω t hB
  have hV := hM.toIsReductionModel
  have g1 := fun i => ((hFirstInput L Ω F t hB X b).2 S M.toReductionData5 hV i).2.1
  have hCAuxPart := (hCAux L Ω F t hB X b S M hM β).2.2.1
  obtain ⟨hKeyFirst, hKeySecond, hBetaSpec8⟩ := hKeyIneq L Ω F t hB X b S M hM β
  obtain ⟨m, m1, hmSpec⟩ := hBetaSpec8 a ha
  have p0 : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ξ hξ => zpow_ne_zero _ fun h => by simpa [h] using (hKeyFirst ξ (m1 ξ hξ)).1
  generalize hp : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at hmSpec p0
  have x0 : M.par β ≠ 0 := fun h => by simp [h] at hCAuxPart
  have hDivNe := div_ne_zero ha p0
  have f1 : ∀ x, M.Over x β → x.order3 (a / p) = 0 := fun x hx => by rw [x.order_div9 hC.existence3 ha p0, (hmSpec x hx).2, sub_self]
  obtain ⟨c, c0, hc⟩ := hV.exists_smul_valuation_eq_one (g1 β.1) hDivNe
  have hRedZero : β ∉ S.nodeSupport2 → β.2.order3 (M.red β.1 (c • (a / p))) = 0 := fun hβ => by
    have := hM.branch_order_eq_sum_endpoint_orders hC hR g1 β hDivNe
    rw [if_neg hβ, add_zero, hV.order_eq hC hR _ hc] at this
    exact this.symm.trans (orderSum_eq_zero f1)
  generalize hk : β.2.order3 (M.red β.1 (c • (a / p))) = k at hRedZero
  have hParPowVal : M.v β.1 (M.par β ^ k) = 1 := by rw [map_zpow₀, hCAuxPart, one_zpow]
  have u1 : M.v β.1 (c • (a / p) / M.par β ^ k) = 1 := by rw [map_div₀, hc, hParPowVal, div_one]
  have hRedDivZero : β.2.order3 (M.red β.1 (c • (a / p) / M.par β ^ k)) = 0 := by
    rw [hV.red_div hc.le hParPowVal, β.2.order_div9 hC.existence3 ((hV.val_eq_one_iff_reduce_ne_zero hc.le).mp hc) ((hV.val_eq_one_iff_reduce_ne_zero hParPowVal.le).mp hParPowVal),
      hV.red_zpow hCAuxPart, β.2.order_zpow2 hC.existence3 ((hV.val_eq_one_iff_reduce_ne_zero hCAuxPart.le).mp hCAuxPart), (hM.par β).2.1, hk, mul_one, sub_self]
  have hValIff := (β.2.val_ne_zero_iff2 hC ((hV.val_eq_one_iff_reduce_ne_zero u1.le).mp u1) (.inr hRedDivZero.ge)).mpr hRedDivZero
  have l1 := β.2.sub_val_upperTail_one hC (a := M.red β.1 (c • (a / p) / M.par β ^ k)) (.inr hRedDivZero.ge)
  generalize β.2.val (M.red β.1 (c • (a / p) / M.par β ^ k)) = l at hValIff l1
  have lb := b.valuation_algebra_map_eq_one15 (inv_ne_zero hValIff)
  have hInvNe : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero hValIff)
  refine ⟨(algebraMap L Ω l⁻¹ * c)⁻¹, k, m, _, inv_ne_zero (mul_ne_zero hInvNe c0), hRedZero, m1,
    hU L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (c • (a / p) / M.par β ^ k)) (fun x hx => ?_)
      (by rw [hV.val_smul3, lb, u1, one_mul]) ?_, ?_, fun x hx => (hmSpec x hx).1⟩
  · rw [Algebra.smul_def, x.order_const_mul hC.existence3 hC.valZero hInvNe,
      x.order_div9 hC.existence3 (smul_ne_zero c0 hDivNe) (zpow_ne_zero _ x0), Algebra.smul_def,
      x.order_const_mul hC.existence3 hC.valZero c0, f1 x hx, x.order_zpow2 hC.existence3 x0]
    by_cases hβ : β ∈ S.nodeSupport2
    · simp [hKeySecond hβ x hx]
    · simp [hRedZero hβ]
  · have := β.2.bounded_mul67 hC.existence3 (β.2.ordGe_zero_algebraMap hC.valZero l⁻¹) l1
    rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ hValIff, map_one, ← hV.reduce_algebraMap_smul lb.le u1.le] at this
  · have := zpow_ne_zero k x0
    rw [hp, smul_div_assoc, smul_smul, mul_smul_comm, inv_smul_smul₀ (mul_ne_zero hInvNe c0)]
    field_simp

end ArithmeticCore.ValuedFunctionFields.LocalData
