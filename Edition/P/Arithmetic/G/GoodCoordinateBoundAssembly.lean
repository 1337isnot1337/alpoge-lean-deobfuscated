/- Reading edition
Combines a good coordinate hypothesis with a coefficient bound for a function and a
constant to derive a reduction statement about the valued function field setting.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.U.UpperTailOrderAtPlaces

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem good_coordinate_bound_assembly : InversionPreservesChartStep := by
  intro hC hG hK hConeSpec L Ω F _ _ _ _ _ _ b S V hb hV f l hf
  have k := hK L Ω F b S V hb hV
  have ch := hConeSpec L Ω F b S V hb hV f hf
  have sh : ∀ w, IsGaussValuation2 b w (f - mapConstant Ω l) ↔ IsGaussValuation2 b w f := fun w =>
    ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.algebra_map_le_one l), fun h => by
      simpa [sub_eq_add_neg] using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.algebra_map_le_one (-l))⟩
  have hf' : EnumeratesGaussValuations b V.v (f - mapConstant Ω l)⁻¹ := fun w => by
    rw [← hf w, ← sh]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := hConeSpec L Ω F b S V hb hV _ hf'
  have u1 : ∀ i, V.v i (f - mapConstant Ω l) = 1 := fun i => ((hG L Ω F b hb _ _).2 ((sh _).2 (ch.taylorGaussNorm i))).1
  have r1 : ∀ i, V.red i (f - mapConstant Ω l) = V.red i f - algebraMap L _ l := fun i => by
    rw [hV.red_sub (ch.self.2 i) (by rw [hV.ext]; exact hb.algebra_map_le_one l), hV.chartRegular]
  have hRedSubNe : ∀ i, V.red i f - algebraMap L _ l ≠ 0 := fun i => sub_ne_zero.2 (((k.taylorGaussNorm i f).1 (ch.taylorGaussNorm i)).2 l)
  have p1 : ∀ β, V.IsRegular3 (f - mapConstant Ω l)⁻¹ β ↔ ¬(V.IsRegular3 f β ∧ V.ev β f = l) := fun β => by
    unfold ReductionData5.IsRegular3 ReductionData5.ev
    rw [hV.red_inv (u1 _), r1, ← order_sub_const_ge_one_iff hC, ← not_upperTail_zero_inv_iff hC _ (hRedSubNe _), not_not]
  refine ⟨hf', fun β => ⟨p1 β, ?_⟩, fun β β' h hl => ?_⟩
  · unfold ReductionData5.IsRegular3 ReductionData5.ev
    rw [← order_sub_const_ge_one_iff hC, map_zero, sub_zero, hV.red_inv (u1 _), r1, ← not_upperTail_zero_inv_iff hC _ (inv_ne_zero (hRedSubNe _)), inv_inv,
      upperTail_zero_sub_const_iff hC]
  · have hl' : V.ev β' f ≠ l := h.2.2 f ch.self ▸ hl
    refine ⟨(p1 β).2 fun hh => hl hh.2, (p1 β').2 fun hh => hl' hh.2, fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := exists_pow_clearing_poles hC (sub_ne_zero.2 (ch.mem_or_inv_mem3 _)) ha.1
    have hp : ∀ i, V.v i ((f - mapConstant Ω l) ^ n) ≤ 1 := fun i => by simp [u1]
    have e : ∀ γ, V.IsRegular3 f γ → V.ev γ f ≠ l → V.ev γ (a * (f - mapConstant Ω l) ^ n) = V.ev γ a * (V.ev γ f - l) ^ n :=
      fun γ h1 h2 => by
        have h3 := (upperTail_zero_sub_const_iff hC γ.2 _ l).2 h1
        unfold ReductionData5.ev
        rw [hV.addLe _ _ _ (ha.2 _) (hp _), hV.red_pow (u1 _).le, r1, γ.2.val_mul50 hC.existence3 hC.dualSpan hC.valZero
          hC.valMul (ch'.reg a ha γ ((p1 γ).2 fun hh => h2 hh.2)) (γ.2.regular_pow3 hC h3 n), γ.2.val_pow2 hC h3,
          γ.2.val_sub18 hC h1 (γ.2.ordGe_zero_algebraMap hC.valZero l), γ.2.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
    have := h.2.2 _ ⟨fun x hx => hn x ((upperTail_zero_sub_const_iff hC x f _).2 hx), fun i => hV.val_mul_le_one2 (ha.2 i) (hp i)⟩
    rw [e β h.1 hl, e β' h.2.1 hl', h.2.2 f ch.self] at this
    exact mul_right_cancel₀ (pow_ne_zero _ (sub_ne_zero.2 hl')) this

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
