/- Reading edition
Shows a valuation agreeing with the base valuation on constants satisfies the desired
extension property for an element, using Gauss behavior hypotheses.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open scoped NNReal Classical

theorem valuation_constant_extension : PoleSumConverseStep := by
  intro hG L Ω F _ _ _ _ _ b hb x B p w hp hx hf
  have hw : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hf c).1
  have hxp : ∀ π : Ω × Ω, x - algebraMap Ω F (p π) ≠ 0 := fun π h => hx (p π) (sub_eq_zero.1 h)
  have hwx : ∀ π : Ω × Ω, 0 < w (x - algebraMap Ω F (p π)) := fun π => by
    simpa [pos_iff_ne_zero] using hxp π
  have hwp : ∀ π : Ω × Ω, w (poleFunction x p π) = b (π.2 - π.1) / w (x - algebraMap Ω F (p π)) := fun π => by
    simp only [poleFunction, map_div₀, hw]
  have hf1 : w (∑ π ∈ B.offDiag, poleFunction x p π) = 1 := by simpa using (hf 0).2
  by_cases h1 : ∃ π ∈ B.offDiag, w (x - algebraMap Ω F (p π)) < b (π.2 - π.1)
  · exfalso
    obtain ⟨π, hπ, hlt⟩ := h1
    have hOneLtPole : 1 < w (poleFunction x p π) := by
      rw [hwp, one_lt_div (hwx π)]
      exact hlt
    have hOtherPolesLeOne : ∀ π' ∈ B.offDiag.erase π, w (poleFunction x p π') ≤ 1 := by
      intro π' h'
      obtain ⟨hPairNe, h'⟩ := Finset.mem_erase.1 h'
      have f1 := hp.proximity2 π hπ π' h' hPairNe.symm
      have f2 := hp.proximity2 π' h' π hπ hPairNe
      rw [b.map_sub_swap (p π')] at f2
      have e1 : x - algebraMap Ω F (p π') = (x - algebraMap Ω F (p π)) + algebraMap Ω F (p π - p π') := by
        rw [map_sub]; ring
      have hlt' : w (x - algebraMap Ω F (p π)) < w (algebraMap Ω F (p π - p π')) := by
        rw [hw]; exact hlt.trans_le f1
      have e2 : w (x - algebraMap Ω F (p π')) = b (p π - p π') := by
        rw [e1, w.map_add_eq_of_lt_right hlt', hw]
      rw [hwp, div_le_one₀ (hwx π'), e2]
      exact f2
    have hOtherSumLtPole : w (∑ π' ∈ B.offDiag.erase π, poleFunction x p π') < w (poleFunction x p π) :=
      (w.map_sum_le hOtherPolesLeOne).trans_lt hOneLtPole
    rw [← Finset.add_sum_erase _ _ hπ, w.map_add_eq_of_lt_left hOtherSumLtPole] at hf1
    exact (ne_of_gt hOneLtPole) hf1
  · push Not at h1
    have hle : ∀ π ∈ B.offDiag, w (poleFunction x p π) ≤ 1 := fun π hπ => by
      rw [hwp, div_le_one₀ (hwx π)]
      exact h1 π hπ
    by_contra hno
    push Not at hno
    have hcong : ∀ π ∈ B.offDiag, ∃ l : L, w (poleFunction x p π - mapConstant Ω l) < 1 := by
      intro π hπ
      by_contra hn
      push Not at hn
      have hB := Finset.mem_offDiag.1 hπ
      have hc : π.2 - π.1 ≠ 0 := sub_ne_zero.2 hB.2.2.symm
      have hbc : 0 < b (π.2 - π.1) := by simpa [pos_iff_ne_zero] using hc
      have hc' : algebraMap Ω F (π.2 - π.1) ≠ 0 := (_root_.map_ne_zero _).2 hc
      have hg : IsGaussValuation2 b w (poleFunction x p π) :=
        ((hG L Ω F b hb w (poleFunction x p π)).1 hw).2 ⟨hle π hπ, fun l => not_lt.2 (hn l)⟩
      have hg2 := ((hG L Ω F b hb w _).2 hg).2.1
      have he : b ((p π - π.1) / (π.2 - π.1)) ≤ 1 := by
        rw [map_div₀, hp.base_offDiag_eq π hπ, div_self hbc.ne']
      have hg3 := ((hG L Ω F b hb w _).2 hg2).2.2.2 1 _ (by simp) he
      apply hno π hπ
      convert hg3 using 1
      simp only [normalizedCoordinate2, poleFunction, map_one, one_mul, inv_div, map_div₀, map_sub]
      field_simp
      ring
    let l : Ω × Ω → L := fun π => if h : π ∈ B.offDiag then Classical.choose (hcong π h) else 0
    have hl : ∀ π ∈ B.offDiag, w (poleFunction x p π - mapConstant Ω (l π)) < 1 := fun π hπ => by
      simp only [l, dif_pos hπ]
      exact Classical.choose_spec (hcong π hπ)
    have e1 : (∑ π ∈ B.offDiag, poleFunction x p π) - mapConstant Ω (∑ π ∈ B.offDiag, l π) =
        ∑ π ∈ B.offDiag, (poleFunction x p π - mapConstant Ω (l π)) := by
      simp only [mapConstant, map_sum, Finset.sum_sub_distrib]
    have hsum : w ((∑ π ∈ B.offDiag, poleFunction x p π) - mapConstant Ω (∑ π ∈ B.offDiag, l π)) < 1 := by
      rw [e1]; exact w.map_sum_lt one_ne_zero hl
    have hgf := (((hG L Ω F b hb w _).1 hw).1 hf).2 (∑ π ∈ B.offDiag, l π)
    exact hgf hsum

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
