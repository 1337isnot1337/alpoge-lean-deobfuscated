/- Reading edition
Proves the uniform bounds step for reduction models by valuation estimates. A key
auxiliary fact is that b(l·c − ξ) equals max(b(c), b(ξ)) for cofinitely many base scalars
l.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

private theorem eventually_valuation_sub_eq_max {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hR : MeanValueAxioms L t) (b : NormalizedPlace L t) {c : Ω}
    (hc : c ≠ 0) (ξ : Ω) : ∀ᶠ l in Filter.cofinite, b.1 (algebraMap L Ω l * c - ξ) = max (b.1 c) (b.1 ξ) := by
  rcases le_or_gt (b.1 ξ) (b.1 c) with h | h
  · obtain ⟨l₀, h₀⟩ := hR.residue b (ξ / c) (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
    filter_upwards [Filter.eventually_cofinite_ne l₀] with l hl
    have e : algebraMap L Ω l * c - ξ = c * (algebraMap L Ω (l - l₀) - (ξ / c - algebraMap L Ω l₀)) := by
      rw [map_sub]
      field_simp
      ring
    have h1 := b.valuation_algebra_map_eq_one15 (sub_ne_zero.2 hl)
    rw [e, map_mul, Valuation.map_sub_eq_of_lt_left _ (h₀.trans_eq h1.symm), h1, mul_one, max_eq_left h]
  · refine Filter.Eventually.of_forall fun l => ?_
    rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right]
    rw [map_mul]
    exact (mul_le_of_le_one_left' (b.valuation_algebra_map_le_one12 l)).trans_lt h

theorem uniform_bounds_step_holds : UniformBoundsStep := by
  intro G _ hF hV hC L Ω F _ _ _ _ _ _ t hB X b S M hM β c hc hmid
  have cl := G.saturated_of_lift_base
  have := hB.infinite_base
  obtain ⟨P, hP, h⟩ := hC L Ω F t hB X b S M hM β c hc hmid
  have hValAlg : ∀ l e, (P l).val (algebraMap Ω F e) = e := fun l e =>
    (P l).valuation_algebraMap_eq_one3 cl.existence3 cl.dualSpan cl.valZero cl.valMul e
  have ex : ∀ a, ∃ s, ∀ᶠ l in Filter.cofinite, (P l).OrderAtLeast3 0 a ∧ b.1 ((P l).val a) = s := fun a => by
    by_cases ha : a = 0
    · exact ⟨0, .of_forall fun l => ⟨Or.inl ha, by rw [ha, ← map_zero (algebraMap Ω F), hValAlg, map_zero]⟩⟩
    · obtain ⟨s, -, hs⟩ := h a ha
      exact ⟨s, hs.mono fun l h => ⟨Or.inr h.1.ge, h.2⟩⟩
  choose μ hμ using ex
  have const : ∀ e, μ (algebraMap Ω F e) = b.1 e := fun e => by
    obtain ⟨l, -, h⟩ := (hμ (algebraMap Ω F e)).exists
    rw [← h, hValAlg]
  let m : Valuation F ℝ≥0 :=
    { toFun := μ
      map_zero' := by simpa using const 0
      map_one' := by simpa using const 1
      map_mul' := fun a a' => by
        obtain ⟨l, h1, h2, h3⟩ := ((hμ a).and ((hμ a').and (hμ (a * a')))).exists
        rw [← h1.2, ← h2.2, ← h3.2, (P l).val_mul50 cl.existence3 cl.dualSpan cl.valZero cl.valMul h1.1 h2.1, map_mul]
      map_add_le_max' := fun a a' => by
        obtain ⟨l, h1, h2, h3⟩ := ((hμ a).and ((hμ a').and (hμ (a + a')))).exists
        change μ (a + a') ≤ max (μ a) (μ a')
        rw [← h1.2, ← h2.2, ← h3.2, (P l).val_add16 cl.existence3 cl.dualSpan cl.valZero cl.valMul h1.1 h2.1]
        exact Valuation.map_add _ _ _ }
  have hm : M.IsMidValuation b.1 β c m := by
    refine ⟨fun e => ⟨const e, ?_⟩, fun a ha => ?_⟩
    · obtain ⟨l, h1, h2, hl⟩ := ((hμ (M.par β / algebraMap Ω F c - algebraMap Ω F e)).and
        ((eventually_valuation_sub_eq_max (G.degreeSub.mean L Ω t hB) b one_ne_zero e).and (Filter.eventually_cofinite_ne 0))).exists
      have h3 := (hM.par β).1.1 _ (hP l hl).1
      have h4 : algebraMap Ω F c ≠ 0 := by simpa using hc
      have h5 := cl.valZero Ω F (P l) c hc
      have hParVal : (P l).OrderAtLeast3 0 (M.par β / algebraMap Ω F c) := by
        simpa [div_eq_mul_inv] using (P l).bounded_mul67 cl.existence3 h3 ((P l).inv_upperTail_zero cl h4 h5)
      change μ _ = _
      rw [← h1.2, (P l).val_sub18 cl hParVal ((P l).ordGe_zero_algebraMap cl.valZero e), (P l).val_div5 cl h3 h4 h5, (hP l hl).2, hValAlg, hValAlg,
        mul_div_cancel_right₀ _ hc]
      simpa using h2
    · obtain ⟨l, h1, hl⟩ := ((hμ a).and (Filter.eventually_cofinite_ne 0)).exists
      have h2 := ((hV L Ω F t hB X b S M hM β).2 a ha).2 _ (hP l hl).1
      change μ a ≤ 1
      rw [← h1.2, ← sub_add_cancel ((P l).val a) (algebraMap L Ω (β.2.val (M.red β.1 a)))]
      exact Valuation.map_add_le _ h2.le (b.valuation_algebra_map_le_one12 _)
  refine ⟨m, hm, fun c' m' hc' hm' => Valuation.ext fun a => ?_⟩
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
  have hc0 : c' ≠ 0 := fun h => hc (by simpa [h] using hc'.symm)
  have line : ∀ ξ, m' (M.par β - algebraMap Ω F ξ) = m (M.par β - algebraMap Ω F ξ) := fun ξ => by
    rw [hm.1.sub_const_of_scaled hc, hm'.1.sub_const_of_scaled hc0, hc']
  have par : m' (M.par β) = m (M.par β) := by simpa using line 0
  obtain ⟨e, k, n, u, -, -, -, hu, rfl, -⟩ := hF L Ω F t hB X b S M hM β a ha
  simp only [hm.1.apply_smul, hm'.1.apply_smul, map_mul, Finsupp.prod, map_prod, map_zpow₀, line, par,
    hu.valuation_eq_one_of_bounded cl m hm.2, hu.valuation_eq_one_of_bounded cl m' hm'.2]

end ArithmeticCore.ValuedFunctionFields.LocalData
