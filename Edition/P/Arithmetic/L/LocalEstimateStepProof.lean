/- Reading edition
Proves the local estimate step for regular elements at special skeleton nodes of reduction
models. It uses the ground structure, coordinate data, denominator clearing and value
bounds.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem local_estimate_holds : LocalEstimateStep := by
  intro G hGGrowth hGAux hF L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ a hreg h1
  have cl := G.saturated_of_lift_base
  have hV := hM.toIsReductionModel
  have ha : a ≠ 0 := fun h => by simp [h] at h1
  obtain ⟨-, co, v1, -⟩ := hGGrowth L Ω F t hB X b S M hM β
  have exists_integral_scale_of_house_bound := (hGAux L Ω F t hB X b S M hM β).1
  obtain ⟨e, k, n, u, -, -, hn, hu, rfl, hFactor⟩ := hF L Ω F t hB X b S M hM β a ha
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at v1
  have pos : ∀ ξ ∈ n.support, 0 ≤ n ξ := fun ξ h => by
    obtain ⟨x, ⟨hx, rfl⟩, -⟩ := co ξ (hn ξ h)
    exact hFactor x hx ▸ (x.upperTail_iff_of_ne_zero ha).1 (hreg x hx)
  obtain ⟨u1, hParVal⟩ := hu.2 β (Set.mem_insert _ _)
  have p1 : ∀ ξ ∈ n.support, M.v β.1 ((M.par β - algebraMap Ω F ξ) ^ n ξ) = 1 := fun ξ h => by
    rw [map_zpow₀, (exists_integral_scale_of_house_bound ξ (hn ξ h)).1, one_zpow]
  have p2 : M.v β.1 (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = 1 := by
    rw [Finsupp.prod, map_prod, Finset.prod_eq_one p1]
  have hParPow : M.v β.1 (M.par β ^ k) = 1 := by rw [map_zpow₀, v1, one_zpow]
  have he : b.1 e = 1 := by rwa [hV.val_smul3, map_mul, map_mul, p2, hParPow, u1, mul_one, mul_one, mul_one] at h1
  have zp : ∀ {K : Type} [CommGroupWithZero K] (y : K), y ≠ 0 →
      ∏ ξ ∈ n.support, y ^ n ξ = y ^ ∑ ξ ∈ n.support, n ξ := by
    intro K _ y hy
    induction n.support using Finset.cons_induction with
    | empty => simp
    | cons ξ T h ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hy]
  have hr0 : M.red β.1 (M.par β) ≠ 0 := (hV.val_eq_one_iff_reduce_ne_zero v1.le).1 v1
  have ord : β.2.order3 (M.red β.1 (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u))) =
      k + ∑ ξ ∈ n.support, n ξ := by
    have hProdLeOne := hV.val_mul_le_one2 hParPow.le p2.le
    obtain ⟨l, hl, -, h⟩ := hV.exists_const_residue_mul (G.degreeSub.mean L Ω t hB) he (hV.val_mul_le_one2 hProdLeOne u1.le)
    rw [h, β.2.order_const_mul cl.existence3 cl.valZero hl, hV.addLe _ _ _ hProdLeOne u1.le, hV.addLe _ _ _ hParPow.le p2.le,
      hV.red_zpow v1, Finsupp.prod, (hV.reduce_prod3 _ _ fun ξ h => (p1 ξ h).le).1,
      Finset.prod_congr rfl fun ξ h => (hV.red_zpow (exists_integral_scale_of_house_bound ξ (hn ξ h)).1 _).trans (by rw [(exists_integral_scale_of_house_bound ξ (hn ξ h)).2.1]),
      zp _ hr0, ← zpow_add₀ hr0, cl.existence3 _ _ _ _ _ (zpow_ne_zero _ hr0) (β.2.ne_zero_of_close_one cl hParVal),
      β.2.order_eq_zero_of_close_one cl hParVal, β.2.order_zpow2 cl.existence3 hr0, (hM.par β).2.1, mul_one, add_zero]
  have main : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b.1 c) → (∀ f ∈ M.CoordPolynomial β, w f ≤ 1) →
      (∀ ξ ∈ n.support, w (M.par β) ≤ w (M.par β - algebraMap Ω F ξ)) →
      size2 (w (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u))) ≤
        (k + ∑ ξ ∈ n.support, n ξ : ℤ) * size2 (w (M.par β)) := by
    intro w hw hO hle
    have h0 : w (M.par β) ≠ 0 := by simpa using hx0
    have : w (M.par β) ^ (k + ∑ ξ ∈ n.support, n ξ) ≤
        w (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u)) := by
      rw [Algebra.smul_def, map_mul, hw, he, one_mul, map_mul, hu.valuation_eq_one_of_bounded cl w hO, mul_one, map_mul, map_zpow₀,
        zpow_add₀ h0, ← zp _ h0, Finsupp.prod, map_prod]
      refine mul_le_mul_right (Finset.prod_le_prod' fun ξ h => ?_) _
      rw [map_zpow₀]
      exact zpow_le_zpow_left₀ (pos ξ h) zero_le (hle ξ h)
    have h2 := Real.log_le_log (by exact_mod_cast pos_iff_ne_zero.2 (zpow_ne_zero _ h0)) (NNReal.coe_le_coe.2 this)
    rw [NNReal.coe_zpow, Real.log_zpow] at h2
    unfold size2
    linarith
  rw [ord]
  refine ⟨main _ (hV.ext _) (fun f hf => hf.2.2) fun ξ h => ?_, fun c m hc hm => ?_⟩
  · rw [(exists_integral_scale_of_house_bound ξ (hn ξ h)).2.2 hβ]
    exact ((hn ξ h).2 hβ).le
  · have hc0 : c ≠ 0 := fun h => by simpa [h] using hc.2 hβ
    have par : m (M.par β) = b.1 c := by simpa using hm.1.sub_const_of_scaled hc0 0
    rw [← par]
    exact main m hm.1.algebraMap_apply2 hm.2 fun ξ _ => by rw [par, hm.1.sub_const_of_scaled hc0]; exact le_max_left _ _

end ArithmeticCore.ValuedFunctionFields.LocalData
