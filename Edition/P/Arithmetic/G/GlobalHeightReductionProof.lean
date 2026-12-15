/- Reading edition
Proves the global height reduction by combining a standard filtration with coordinate and
coefficient bounds for a function at each place and a chosen point.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem global_height_reduction2 : FirstMomentLowerBoundReduction := by
  intro hC hK hFieldAux L Ω F _ _ _ _ _ _ b S V hb hV X B f hT π hπ β
  have ch := hFieldAux L Ω F b S V hb hV f hT.full
  obtain ⟨p, hp, hA⟩ := hT.pole
  have hx : ∀ c, X.x - algebraMap Ω F c ≠ 0 := fun c h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  have hc : π.2 - π.1 ≠ 0 := sub_ne_zero.2 (Finset.mem_offDiag.1 hπ).2.2.symm
  have hbc : 0 < b (π.2 - π.1) := by simpa [pos_iff_ne_zero] using hc
  have hc' : algebraMap Ω F (π.2 - π.1) ≠ 0 := (_root_.map_ne_zero _).2 hc
  set c := π.2 - π.1 with hDiff30
  set h := poleFunction X.x p π with hh
  have hMemA : h ∈ V.A Ω f := hA π hπ
  have hNeZero : h ≠ 0 := div_ne_zero hc' (hx _)
  have hr : ∀ γ, V.IsRegular3 f γ → V.v γ.1 h ≤ 1 ∧ V.IsRegular3 h γ := fun γ hγ => ⟨hMemA.2 _, ch.reg h hMemA γ hγ⟩
  have key : ∀ e, normalizedCoordinate2 X.x e (e + π.2 - π.1) * h = 1 - algebraMap Ω F ((e - p π) / c) * h := fun e => by
    have : e + π.2 - π.1 - e = c := by rw [hDiff30]; ring
    simp only [normalizedCoordinate2, this, hh, poleFunction, ← hDiff30, map_div₀, map_sub (algebraMap Ω F) e]
    field_simp [hx (p π)]
    ring
  have hκ : ∀ e, b (e - π.1) ≤ b c → b ((e - p π) / c) ≤ 1 := fun e he => by
    rw [map_div₀, div_le_one₀ hbc]
    simpa using b.map_sub_le he (hp.base_offDiag_eq π hπ).le
  have hSimplexIff : ∀ γ, V.IsRegular3 f γ → ∀ e, b (e - π.1) ≤ b c → (V.Vanishes γ (normalizedCoordinate2 X.x e (e + π.2 - π.1)) ↔
      b (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) < 1) := fun γ hγ e he => by
    have h1 := vanishes_mul_integral hC hV (vanishes_sub_constantLift_eval hC hb hV (hr γ hγ)) (const_integral_and_weighted hC hb hV (hκ e he)).1
      (const_integral_and_weighted hC hb hV (hκ e he)).2
    rw [← vanishes_algebraMap_iff (β := γ) hC hb hV]
    have e1 : algebraMap Ω F (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) = normalizedCoordinate2 X.x e (e + π.2 - π.1) * h +
        (h - mapConstant Ω (V.ev γ h)) * algebraMap Ω F ((e - p π) / c) := by
      rw [key, map_sub, map_mul, map_one]; ring
    rw [e1]
    refine ⟨fun h2 => vanishes_add hC hV (vanishes_mul_integral hC hV h2 (hr γ hγ).1 (hr γ hγ).2) h1, fun h2 => ?_⟩
    have h3 : V.Vanishes γ (normalizedCoordinate2 X.x e (e + π.2 - π.1) * h) := by simpa using vanishes_sub hC hV h2 h1
    have h4 : ¬V.Vanishes γ h := fun h4 => not_vanishes_one (β := γ) hC hb hV (by
      have := vanishes_add hC hV h3 (vanishes_mul_integral hC hV h4 (const_integral_and_weighted hC hb hV (hκ e he)).1 (const_integral_and_weighted hC hb hV (hκ e he)).2)
      rw [key] at this
      simpa [mul_comm] using this)
    have h5 := unit_of_bounded_regular_not_vanishing hC hV (hr γ hγ) h4
    simpa [hNeZero] using vanishes_mul_integral hC hV h3 h5.2.2.1 h5.2.2.2
  have out : ∀ γ, V.IsRegular3 f γ → (V.Vanishes γ (normalizedCoordinate2 X.x π.1 π.2)⁻¹ ↔ V.ev γ h = 0) := fun γ hγ => by
    have hKeyAtBase := key π.1
    rw [add_sub_cancel_left] at hKeyAtBase
    have hd : normalizedCoordinate2 X.x π.1 π.2 ≠ 0 := div_ne_zero (hx _) hc'
    have hk := hκ π.1 (by simp)
    have r1 : V.v γ.1 (normalizedCoordinate2 X.x π.1 π.2 * h) ≤ 1 ∧ V.IsRegular3 (normalizedCoordinate2 X.x π.1 π.2 * h) γ := by
      have := bounded_regular_add hC hV (const_integral_and_weighted (β := γ) (c := 1) hC hb hV (by simp))
        (bounded_regular_mul hC hV (const_integral_and_weighted (c := -((π.1 - p π) / c)) hC hb hV (by rwa [Valuation.map_neg])) (hr γ hγ))
      rw [hKeyAtBase]
      simpa only [map_one, map_neg, neg_mul, ← sub_eq_add_neg] using this
    refine ⟨fun h2 => ((vanishes_iff_bounded_regular_eval_zero hC).1 ?_).2.2, fun h2 => ?_⟩
    · simpa [hd] using vanishes_mul_integral hC hV h2 r1.1 r1.2
    · have h3 : V.Vanishes γ h := (vanishes_iff_bounded_regular_eval_zero hC).2 ⟨(hr γ hγ).1, (hr γ hγ).2, h2⟩
      have h4 : ¬V.Vanishes γ (normalizedCoordinate2 X.x π.1 π.2 * h) := fun h4 => not_vanishes_one (β := γ) hC hb hV (by
        have := vanishes_add hC hV h4 (vanishes_mul_integral hC hV h3 (const_integral_and_weighted hC hb hV hk).1 (const_integral_and_weighted hC hb hV hk).2)
        rw [hKeyAtBase] at this
        simpa [mul_comm] using this)
      have h5 := unit_of_bounded_regular_not_vanishing hC hV r1 h4
      have := vanishes_mul_integral hC hV h3 h5.2.2.1 h5.2.2.2
      rwa [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hNeZero, mul_one] at this
  refine ⟨fun β' hg => ⟨?_, fun e he => ?_⟩, fun y e hy hyx hyAux heB he => ?_⟩
  · rw [out β hg.1, out β' hg.2.1, hg.2.2 h hMemA]; exact id
  · rw [hSimplexIff β hg.1 e he, hSimplexIff β' hg.2.1 e he, hg.2.2 h hMemA]; exact id
  · rw [hSimplexIff β hy.1 e he]
    have hyh : y.OrderAtLeast3 0 h := hMemA.1 y hy.2.1
    have e2 : h * (X.x - algebraMap Ω F (p π)) = algebraMap Ω F c := div_mul_cancel₀ _ (hx _)
    have hValMulEqC : y.val h * (e - p π) = c := by
      have := congrArg y.val e2
      rwa [y.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hyh
        (y.bounded_sub8 hC.existence3 hC.dualSpan hyx (y.ordGe_zero_algebraMap hC.valZero _)), y.val_sub18 hC hyx (y.ordGe_zero_algebraMap hC.valZero _),
        y.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul, y.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul,
        hyAux] at this
    have hOneSubEq : 1 - (e - p π) / c * algebraMap L Ω (V.ev β h) =
        (y.val h - algebraMap L Ω (V.ev β h)) * ((e - p π) / c) := by
      rw [sub_mul, ← mul_div_assoc, hValMulEqC, div_self hc, mul_comm]
    rw [hOneSubEq, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hy.2.2 h hMemA) (hκ e he)

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
