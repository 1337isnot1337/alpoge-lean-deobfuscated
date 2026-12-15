/- Reading edition
Proves the controlled generators step, giving generator families with bounded norms on all
pre-models. It is derived from the skeleton axioms, coordinate cover data and
compatibility of reduction with differentials.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem controlled_generators_holds : GeneratorPropertiesOfMarkedBranches := by
  intro G hS hLiftBase hGenProp hR hVx
  have cl := G.saturated_of_lift_base
  suffices h : holdsForAllPreModels fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.order3 (M.gen X β) = X.K x) ∧
      M.differentialNorm X (-1) β.1 (M.gen X β) = 1 ∧ β.2.order3 (M.reduceQuotientByDerivPow X (-1) (M.gen X β) β.1 / S.gen β) = 0 ∧
      (β ∈ S.nodeSupport2 → M.gen X (S.other4 β) = -M.gen X β ∧ β.2.OrderAtLeast3 1 (M.reduceQuotientByDerivPow X (-1) (M.gen X β) β.1 / S.gen β - 1)) by
    refine ⟨fun L Ω F _ _ _ _ _ _ t hB X b S M hM β => ?_, fun L Ω F _ _ _ _ _ _ t hB X b S M hM β =>
      (h L Ω F t hB X b S M hM β).2.2.2⟩
    obtain ⟨h1, h2, h3, h4⟩ := h L Ω F t hB X b S M hM β
    refine ⟨h1, h2, ?_, h3⟩
    by_cases hβ : β ∈ S.nodeSupport2
    · have := (h L Ω F t hB X b S M hM (S.other4 β)).2.1
      rwa [(h4 hβ).1, GaussianRayAgreement.differentialNorm, neg_div, Valuation.map_neg] at this
    · rwa [S.not_mem_branches_iff.1 hβ]
  intro L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hV := hM.toIsReductionModel
  have basic : ∀ γ : S.ComponentPlace, M.v γ.1 (X.D (M.par γ) / X.D (M.z γ.1)) = 1 := fun γ => by
    obtain ⟨h1, -, h2⟩ := hVx L Ω F t hB X b S M hM γ.1
    rw [map_div₀, (h1 _ (hM.par γ).1.2.1 fun c hc => ?_).2, div_self (by simpa using h2)]
    exact ((S.X γ.1).derivation_ne_zero_of_order_one3 cl.valZero cl.valMul2 cl.valInv γ.2 (hM.par γ).2.1) (by simp [hc])
  have hD : ∀ γ : S.ComponentPlace, X.D (M.par γ) ≠ 0 := fun γ h => by simpa [h] using basic γ
  obtain ⟨co, -, v1, -⟩ := hLiftBase L Ω F t hB X b S M hM β
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at v1
  have hn : M.v β.1 (if β ∈ S.nodeSupport2 then M.par β else 1) = 1 := by split_ifs <;> simp [v1]
  have e : M.gen X β / X.D (M.z β.1) ^ (-1 : ℤ) =
      (if β ∈ S.nodeSupport2 then M.par β else 1) / (X.D (M.par β) / X.D (M.z β.1)) := by
    rw [GaussianRayAgreement.gen, zpow_neg_one, div_inv_eq_mul, div_div_eq_mul_div, div_mul_eq_mul_div]
  have ho := (hM.par β).2.1
  have hu := β.2.order_uniformizer cl.valNeZero
  have hu0 := β.2.uniformizer_ne_zero4 cl.valNeZero
  have hr0 : M.red β.1 (M.par β) ≠ 0 := (hV.val_eq_one_iff_reduce_ne_zero v1.le).1 v1
  obtain ⟨d1, hOrderEq⟩ := (S.X β.1).canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 β.2 ho
  have hrf : M.reduceQuotientByDerivPow X (-1) (M.gen X β) β.1 =
      (if β ∈ S.nodeSupport2 then M.red β.1 (M.par β) else 1) / (S.X β.1).D (M.red β.1 (M.par β)) := by
    rw [GaussianRayAgreement.reduceQuotientByDerivPow, e, hV.red_div hn.le (basic β), ← hR L Ω F t hB X b S M hM β.1 _ v1.le, GaussianRayAgreement.reduceQuotientByDerivPow, zpow_one]
    split_ifs <;> simp [hV.red_one]
  obtain ⟨-, hcusp, hgen, -⟩ := hS L S
  have hRatFuncNe : M.reduceQuotientByDerivPow X (-1) (M.gen X β) β.1 ≠ 0 := by
    rw [hrf]
    split_ifs <;> simp [hr0, d1]
  have hJointZero : β.2.order3 (M.reduceQuotientByDerivPow X (-1) (M.gen X β) β.1 / S.gen β) = 0 := by
    rw [β.2.order_div9 cl.existence3 hRatFuncNe (hgen β).1, (hgen β).2, hcusp, hrf, hOrderEq]
    split_ifs
    · rw [β.2.order_div9 cl.existence3 hr0 d1, ho]
      ring
    · rw [one_div, β.2.valuation_order_inv cl.existence3 d1]
      ring
  refine ⟨fun x hx => ?_, by rw [GaussianRayAgreement.differentialNorm, e, map_div₀, hn, basic, div_one], hJointZero, fun hβ => ⟨?_, ?_⟩⟩
  · have := cl.valSub2 Ω F X x _ (co x hx).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [this, GaussianRayAgreement.gen]
    split_ifs with hβ
    · rw [x.order_div9 cl.existence3 hx0 (hD β), (hGenProp L Ω F t hB X b S M hM β).2.1 hβ x hx, zero_sub]
    · rw [one_div, x.valuation_order_inv cl.existence3 (hD β)]
  · obtain ⟨c, -, -, hc⟩ := (hM.par β).2.2 hβ
    have := congrArg X.D hc
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul] at this
    rw [GaussianRayAgreement.gen, GaussianRayAgreement.gen, if_pos hβ, if_pos (S.swap_mem_branches_iff.2 hβ), ← neg_div, div_eq_div_iff (hD _) (hD _)]
    linear_combination this
  · have h1 := cl.dualCount L _ (S.X β.1) β.2 _ hr0
    rw [cl.basisBound L _ (S.X β.1) β.2 _ _ hu (Or.inr (by rw [β.2.order_div9 cl.existence3 d1 hr0, ho, hOrderEq]; omega)), ho] at h1
    have h2 : (M.reduceQuotientByDerivPow X (-1) (M.gen X β) β.1 / S.gen β)⁻¹ = (S.X β.1).D (M.red β.1 (M.par β)) / M.red β.1 (M.par β) *
        β.2.uniformizer5 / (S.X β.1).D β.2.uniformizer5 := by
      rw [hrf, NodalConfiguration.gen, if_pos hβ, if_pos hβ, inv_div, div_eq_mul_inv, inv_div]
      ring
    have h3 := β.2.sub_val_upperTail_one cl (β.2.inv_upperTail_zero cl (div_ne_zero hRatFuncNe (hgen β).1) hJointZero)
    rw [congrArg β.2.val h2, h1, Int.cast_one, map_one] at h3
    simpa only [inv_inv] using β.2.inv_close_one_at_place cl h3

end ArithmeticCore.ValuedFunctionFields.LocalData
