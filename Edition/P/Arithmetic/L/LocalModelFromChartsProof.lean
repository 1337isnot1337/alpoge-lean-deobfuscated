/- Reading edition
Builds a local model from chart data by applying closure and bound hypotheses at a nodal
branch.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.U.UpperTailOrderAtPlaces

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem local_model_from_charts_holds : LocalModelFromCharts := by
  intro hC hK hD hB L Ω F _ _ _ _ _ _ b S V hb hV f β hn hβ a ha
  have ch := hD L Ω F b S V hb hV f hn.full
  obtain ⟨R, hR⟩ := ch.ring
  let M : Submonoid F :=
    { carrier := {s | s ∈ V.A Ω f ∧ V.ev β s = 1}
      mul_mem' h h' := ⟨hR.le (R.mul_mem (hR.ge h.1) (hR.ge h'.1)),
        by rw [ch.eventually_map_mul_on_finsets β hβ _ h.1 _ h'.1, h.2, h'.2, one_mul]⟩
      one_mem' := ⟨hR.le R.one_mem, by simpa using ch.evalConst β 1 1 (by simp)⟩ }
  have kill : ∀ x : Place5 Ω F, x.OrderAtLeast3 0 f → ¬V.Compatibility2 b f β x → ∃ s ∈ M, x.OrderAtLeast3 1 s := fun x hx h => by
    obtain ⟨g, hg, h1⟩ : ∃ g ∈ V.A Ω f, 1 ≤ b (x.val g - algebraMap L Ω (V.ev β g)) := by
      by_contra hh
      push Not at hh
      exact h ⟨hβ, hx, hh⟩
    set c := x.val g - algebraMap L Ω (V.ev β g) with hc
    have c0 : c ≠ 0 := fun h0 => by simp [h0] at h1
    have ci := ch.const (-c⁻¹) (by rw [Valuation.map_neg, map_inv₀]; exact inv_le_one_of_one_le₀ h1)
    have cm := ch.const _ (hb.algebra_map_le_one (-V.ev β g))
    have m1 : g + mapConstant Ω (-V.ev β g) ∈ V.A Ω f := hR.le (R.add_mem (hR.ge hg) (hR.ge cm))
    have hMulMem := hR.le (R.mul_mem (hR.ge m1) (hR.ge ci))
    refine ⟨_, ⟨hR.le (R.add_mem R.one_mem (hR.ge hMulMem)), ?_⟩, ?_⟩
    · rw [ch.evalAdd2 β hβ _ M.one_mem.1 _ hMulMem, M.one_mem.2, ch.eventually_map_mul_on_finsets β hβ _ m1 _ ci, ch.evalAdd2 β hβ _ hg _ cm,
        ch.evalConst β _ (-V.ev β g) (by simp), add_neg_cancel, zero_mul, add_zero]
    · have := x.bounded_mul67 hC.existence3 (x.sub_val_upperTail_one hC (hg.1 x hx)) (x.ordGe_zero_algebraMap hC.valZero (-c⁻¹))
      rw [add_zero] at this
      convert this using 1
      have e : algebraMap Ω F c * (algebraMap Ω F c)⁻¹ = 1 := mul_inv_cancel₀ (by simpa using c0)
      nth_rewrite 1 [hc] at e
      simp only [mapConstant, map_neg, map_inv₀, map_sub] at e ⊢
      linear_combination -e
  choose! σ hσ hσ' using kill
  obtain ⟨s, hs, -, -, s1, s2, -⟩ := hB L Ω F b S V hb hV f β 0 hn hβ (Or.inl rfl)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i, V.v i (s ^ n * a) ≤ 1 := by
    have : ∀ i, ∃ n : ℕ, V.v i s ^ n * V.v i a ≤ 1 := fun i => by
      by_cases h : V.v i a ≤ 1
      · exact ⟨0, by simpa using h⟩
      · have h0 : 0 < V.v i a := zero_lt_one.trans (not_le.1 h)
        obtain ⟨n, h1⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0)
          (s2 i (by rintro rfl; exact h ha.2.1) (by rintro rfl; exact h ha.2.2))
        exact ⟨n, (mul_le_mul_left h1.le _).trans (inv_mul_cancel₀ h0.ne').le⟩
    choose n hn using this
    refine ⟨Finset.univ.sup n, fun i => ?_⟩
    rw [map_mul, map_pow]
    exact (mul_le_mul_left (pow_le_pow_of_le_one zero_le (hs.2 i) (Finset.le_sup (Finset.mem_univ i))) _).trans (hn i)
  have fin : {x : Place5 Ω F | x.OrderAtLeast3 0 f ∧ ¬x.OrderAtLeast3 0 a}.Finite := by
    by_cases h0 : a = 0
    · simp [h0, Place5.OrderAtLeast3]
    · exact (hC.finiteSupport2 Ω F a h0).subset fun x h h1 => h.2 (Or.inr h1.ge)
  have tm : ∀ T ⊆ fin.toFinset, ∏ x ∈ T, σ x ^ (-x.order3 a).toNat ∈ M := fun T hT => M.prod_mem fun x hx =>
    M.pow_mem (hσ x (fin.mem_toFinset.1 (hT hx)).1 fun h => (fin.mem_toFinset.1 (hT hx)).2 (ha.1 x h)) _
  have hPowMem := M.pow_mem (x := s) ⟨hs, s1⟩ n
  have hProdMem := M.mul_mem (tm _ subset_rfl) hPowMem
  refine ⟨_, hProdMem.1, hProdMem.2, fun x hx => ?_, fun i => mul_assoc _ _ a ▸ hV.val_mul_le_one2 ((tm _ subset_rfl).1.2 i) (hn i)⟩
  by_cases h : x.OrderAtLeast3 0 a
  · simpa using x.bounded_mul67 hC.existence3 (hProdMem.1.1 x hx) h
  · rw [← Finset.mul_prod_erase _ _ (fin.mem_toFinset.2 ⟨hx, h⟩)]
    refine x.bounded_mono232 ?_ (x.bounded_mul67 hC.existence3 (x.bounded_mul67 hC.existence3 (x.bounded_mul67 hC.existence3
      (order_pow_ge_of_order_ge_one hC x (hσ' x hx fun hh => h (ha.1 x hh)) _) ((tm _ (Finset.erase_subset _ _)).1.1 x hx)) (hPowMem.1.1 x hx))
      (Or.inr le_rfl))
    omega

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
