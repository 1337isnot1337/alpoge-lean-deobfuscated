/- Reading edition
Derives cover germ facts by combining chart, bound and local model hypotheses at a nodal
branch.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.U.UpperTailOrderAtPlaces

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem cover_germ_facts_holds : ApproxClosureGermReduction := by
  intro hC hK hHyp hS hO hB hL L Ω F _ _ _ _ _ _ b S V hb hV f β hn hβ
  have k := hK L Ω F b S V hb hV
  have ch := hHyp L Ω F b S V hb hV f hn.full
  have hOProp := (hO L Ω F b S V hb hV f hn).2.2
  have go : V.Auxiliary3 Ω f β (S.other4 β) := (hOProp β _ hβ).2 (Or.inr rfl)
  have slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : V.Compatibility2 b f β x), x.order3 a =
      V.normalizedReductionOrder Ω β a + if β ∈ S.nodeSupport2 then V.normalizedReductionOrder Ω (S.other4 β) a else 0 := fun a ha => by
    rw [hS L Ω F b S V hb hV f β a hn.full hβ ha, finsum_cond_eq_finset_sum_filter _ _ {β, S.other4 β} fun γ h _ => by
      simpa using (hOProp β γ hβ).1 h, Finset.filter_true_of_mem fun γ h => (hOProp β γ hβ).2 (by simpa using h)]
    split_ifs with h
    · exact Finset.sum_pair (S.mem_int_image_iff.1 h).symm
    · simp [S.not_mem_branches_iff.1 h]
  have unit : ∀ s ∈ V.A Ω f, ∀ γ, V.IsRegular3 f γ → V.ev γ s = 1 →
      s ≠ 0 ∧ V.v γ.1 s = 1 ∧ V.v γ.1 s⁻¹ ≤ 1 ∧ V.IsRegular3 s⁻¹ γ := fun s hs γ hγ h =>
    unit_of_bounded_regular_not_vanishing hC hV ⟨hs.2 _, ch.reg s hs γ hγ⟩ fun hh => one_ne_zero (h.symm.trans ((vanishes_iff_bounded_regular_eval_zero hC).1 hh).2.2)
  refine ⟨by_contra fun h => ?_, fun a ha => ?_, fun y hy => ?_, slope⟩
  · have pos : ∀ γ, V.IsRegular3 f γ → 1 ≤ V.normalizedReductionOrder Ω γ (f - mapConstant Ω (V.ev γ f)) := fun γ hγ => by
      have h1 : V.v γ.1 (f - mapConstant Ω (V.ev γ f)) = 1 := (ch.taylorGaussNorm _ _).2.trans (max_eq_left (hb.algebra_map_le_one _))
      rw [k.reduceUnit γ _ 1 (by rwa [one_smul]), one_smul]
      exact (γ.2.upperTail_iff_of_ne_zero ((hV.val_eq_one_iff_reduce_ne_zero h1.le).1 h1)).1 (vanishes_sub_constantLift_eval hC hb hV ⟨ch.self.2 _, hγ⟩).2
    have h1 := slope _ (sub_ne_zero.2 (ch.mem_or_inv_mem3 (algebraMap L Ω (V.ev β f))))
    rw [finsum_cond_eq_finset_sum_filter _ _ ∅ fun x hx _ => absurd ⟨x, hx⟩ h, Finset.filter_empty, Finset.sum_empty] at h1
    have h2 := pos β hβ
    have h3 := pos _ go.2.1
    rw [← go.2.2 f ch.self] at h3
    simp only [mapConstant] at h2 h3
    split_ifs at h1 <;> omega
  · obtain ⟨s, hs, s1, hsa⟩ := hL L Ω F b S V hb hV f β hn hβ a ha
    have u := unit s hs β hβ s1
    have hVProp : V.IsRegular3 a β := by
      simpa [u.1] using (bounded_regular_mul hC hV ⟨u.2.2.1, u.2.2.2⟩ ⟨hsa.2 _, ch.reg _ hsa β hβ⟩).2
    refine ⟨hVProp, fun x hx => ?_⟩
    have e1 : V.ev β (s * a) = V.ev β a := by
      unfold ReductionData5.ev at s1 ⊢
      rw [hV.addLe _ _ _ (hs.2 _) ha.2.1,
        β.2.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (ch.reg s hs β hβ) hVProp, s1, one_mul]
    have h1 := hx.2.2 s hs
    have h2 := hx.2.2 _ hsa
    rw [e1, x.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (hs.1 x hx.2.1) (ha.1 x hx)] at h2
    have h3 := hb.le_one_of_sub_algebra_map_lt_one h2
    rw [s1] at h1
    rw [map_mul, (hb.val_eq_one_iff_residue_ne_zero h1).2 one_ne_zero, one_mul] at h3
    have h4 : b ((x.val s - algebraMap L Ω 1) * x.val a) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h3
    convert b.map_sub_lt h2 h4 using 2
    rw [map_one]; ring
  · obtain ⟨s, hs, a, ha, s1, -, r1, r2⟩ := hB L Ω F b S V hb hV f β y hn hβ hy
    have u := unit s hs β hβ s1
    have u' := unit s hs _ go.2.1 (go.2.2 s hs ▸ s1)
    refine ⟨a / s, ⟨fun x hx => ?_, by simpa [u.2.1] using ha.2 _, by simpa [u'.2.1] using ha.2 _⟩, ?_, fun h => ?_⟩
    · have h1 := (x.val_ne_zero_iff2 hC u.1 (hs.1 x hx.2.1)).1 fun h => by simpa [h, s1] using hx.2.2 s hs
      simpa [div_eq_mul_inv] using x.bounded_mul67 hC.existence3 (ha.1 x hx.2.1) (x.inv_upperTail_zero hC u.1 h1)
    · rw [hV.red_div (ha.2 _) u.2.1, r1, mul_div_cancel_right₀ _ ((hV.val_eq_one_iff_reduce_ne_zero (hs.2 _)).1 u.2.1)]
    · rw [hV.red_div (ha.2 _) u'.2.1, r2 h, Algebra.smul_def,
        mul_div_cancel_right₀ _ ((hV.val_eq_one_iff_reduce_ne_zero (hs.2 _)).1 u'.2.1)]

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
