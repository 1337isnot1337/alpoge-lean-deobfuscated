/- Reading edition
Combines standard filtration, coordinate and slope hypotheses with a localized subring of
functions regular at selected places to prove a reduction step for a chosen point and pair
of functions.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem local_subring_reduction_step : NodeProductEquationStep := by
  intro hC hK hS hB L Ω F _ _ _ _ _ _ b S V hb hV β hβ C t g g' ht
  have k := hK L Ω F b S V hb hV
  let R := locSubring V hC β C
  obtain ⟨s, s0, hs⟩ := hB L Ω F b S V hb hV β hβ C t g g' ht
  have lift : ∀ γ ∈ S.nodeSupport2, V.Germ b γ C → ∃ a ∈ V.Loc γ C, γ.2.order3 (V.red γ.1 a) = 1 ∧ V.v (S.other4 γ).1 a < 1 := by
    intro γ hγ h
    obtain ⟨z, hz⟩ := hC.valNeZero _ _ γ.2
    have h0 : γ.2.OrderAtLeast3 0 z := Or.inr (by omega)
    obtain ⟨a, ha, h1, h2⟩ := h.lift z h0
    refine ⟨a, ha, h1 ▸ hz, (hV.regularMem _ _ ha.2.2).1 ?_⟩
    rw [h2 hγ, (γ.2.val_eq_zero_iff hC h0).2 (Or.inr hz.ge), map_zero]
  obtain ⟨a, ha, hLiftA, s2⟩ := lift β hβ g
  obtain ⟨a', ha', hLiftSwap, s1⟩ := lift _ (S.swap_mem_branches_iff.2 hβ) g'
  rw [loc_partner_eq] at ha'
  rw [S.mapEq] at s1
  have hMulLtOne : ∀ (i) (y z : F), V.v i y < 1 → V.v i z ≤ 1 → V.v i (y * z) < 1 := fun i y z h1 h2 => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h2
  have keep : ∀ (i) (y z : F), V.v i y ≤ 1 → V.v i z < 1 → V.red i (y - z) = V.red i y := fun i y z h1 h2 => by
    rw [hV.red_sub h1 h2.le, (hV.regularMem _ _ h2.le).2 h2, sub_zero]
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : Ω, c ≠ 0 ∧ b c < 1 ∧ V.v β.1 (a * a') ≤ b c ∧ V.v (S.other4 β).1 (a * a') ≤ b c := by
    obtain ⟨c₁, h1⟩ := (k.valuationCondition β.1).2 (a * a')
    obtain ⟨c₂, h2⟩ := (k.valuationCondition (S.other4 β).1).2 (a * a')
    have p : a * a' ≠ 0 := mul_ne_zero (by rintro rfl; simp [k.zero, Place5.valuation_order_zero] at hLiftA)
      (by rintro rfl; simp [k.zero, Place5.valuation_order_zero] at hLiftSwap)
    rcases le_total (b c₁) (b c₂) with h | h
    · exact ⟨c₂, by rintro rfl; exact p (by simpa using h2), h2 ▸ hMulLtOne _ _ _ s2 ha'.2.2, h1 ▸ h, h2.le⟩
    · exact ⟨c₁, by rintro rfl; exact p (by simpa using h1), h1 ▸ mul_comm a a' ▸ hMulLtOne _ _ _ s1 ha.2.1, h1.le, h2 ▸ h⟩
  have hBcPos : 0 < b c := by simpa [pos_iff_ne_zero] using c0
  have cp : ∀ n : ℕ, b (c ^ (n + 1)) < 1 := fun n => by rw [map_pow]; exact pow_lt_one₀ zero_le c1 n.succ_ne_zero
  have step : ∀ n : ℕ, ∃ x ∈ V.Loc β C, ∃ y ∈ V.Loc β C, β.2.order3 (V.red β.1 x) = 1 ∧ V.v (S.other4 β).1 x < 1 ∧
      (S.other4 β).2.order3 (V.red (S.other4 β).1 y) = 1 ∧ V.v β.1 y < 1 ∧ ∃ e : Ω, ∃ r ∈ V.Loc β C,
        x * y = algebraMap Ω F e + algebraMap Ω F (c ^ (n + 1)) * r := by
    intro n
    induction n with
    | zero =>
      refine ⟨a, ha, a', ha', hLiftA, s2, hLiftSwap, s1, 0, a * a' / algebraMap Ω F c, ⟨fun x hx => ?_, ?_, ?_⟩, ?_⟩
      · simpa [div_eq_mul_inv] using x.bounded_mul67 hC.existence3 ((R.mul_mem ha ha').1 x hx) (x.ordGe_zero_algebraMap hC.valZero c⁻¹)
      · rw [map_div₀, hV.ext]; exact (div_le_one₀ hBcPos).2 hc.1
      · rw [map_div₀, hV.ext]; exact (div_le_one₀ hBcPos).2 hc.2
      · rw [map_zero, zero_add, zero_add, pow_one, mul_div_cancel₀ _ (by simpa using c0)]
    | succ n ih =>
      obtain ⟨x, hx, y, hy, p1, p2, hValNe17, hIhAux, e, r, hr, he⟩ := ih
      obtain ⟨e', -, r₁, h₁, r₂, h₂, hDecomp⟩ := hS L Ω F b S V hb hV β hβ C g g' x hx y hy p1 p2 hValNe17 hIhAux r hr
      have cm := algebra_map_mem_loc_of_le_one V hC hV β C (cp n).le
      have q : ∀ i z, V.v i z ≤ 1 → V.v i (algebraMap Ω F (c ^ (n + 1)) * z) < 1 := fun i z h =>
        hMulLtOne _ _ _ ((hV.ext _ _).trans_lt (cp n)) h
      refine ⟨_, R.sub_mem hx (R.mul_mem cm h₂), _, R.sub_mem hy (R.mul_mem cm h₁), ?_,
        Valuation.map_sub_lt _ p2 (q _ _ h₂.2.2), ?_, Valuation.map_sub_lt _ hIhAux (q _ _ h₁.2.1), e + c ^ (n + 1) * e',
        _, R.mul_mem (R.pow_mem (algebra_map_mem_loc_of_le_one V hC hV β C c1.le) n) (R.mul_mem h₁ h₂), ?_⟩
      · rwa [keep _ _ _ hx.2.1 (q _ _ h₂.2.1)]
      · rwa [keep _ _ _ hy.2.2 (q _ _ h₁.2.2)]
      · simp only [map_add, map_mul, map_pow] at he ⊢
        linear_combination he + algebraMap Ω F c ^ (n + 1) * hDecomp
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one s0 c1
  obtain ⟨x, hx, y, hy, p1, p2, hValNe17, -, e, r, hr, he⟩ := step n
  have hValOne : V.v (S.other4 β).1 y = 1 := (hV.val_eq_one_iff_reduce_ne_zero hy.2.2).2 fun h => by simp [h, Place5.valuation_order_zero] at hValNe17
  have lt : b (c ^ (n + 1)) < V.v (S.other4 β).1 x := by
    rw [map_pow]
    exact ((pow_le_pow_of_le_one zero_le c1.le n.le_succ).trans_lt hn).trans_le (hs x hx p1)
  have be : b e = V.v (S.other4 β).1 x := by
    have h1 : V.v (S.other4 β).1 (algebraMap Ω F (c ^ (n + 1)) * r) < V.v (S.other4 β).1 (x * y) := by
      rw [map_mul, map_mul, hValOne, mul_one, hV.ext]
      exact (mul_le_of_le_one_right zero_le hr.2.2).trans_lt lt
    have h2 := Valuation.map_sub_eq_of_lt_left _ h1
    rwa [map_mul, hValOne, mul_one, he, add_sub_cancel_right, hV.ext] at h2
  have e0 : 0 < b e := be ▸ zero_le.trans_lt lt
  have e1 : e ≠ 0 := by simpa [pos_iff_ne_zero] using e0
  have κ : b (c ^ (n + 1) / e) < 1 := by rw [map_div₀, div_lt_one₀ e0, be]; exact lt
  set u := 1 + algebraMap Ω F (c ^ (n + 1) / e) * r with hu
  have q : ∀ i, V.v i r ≤ 1 → V.v i u = 1 ∧ V.red i u = 1 := fun i h => by
    have h1 := hMulLtOne i _ _ ((hV.ext _ _).trans_lt κ) h
    exact ⟨Valuation.map_one_add_of_lt _ h1, by
      rw [hu, hV.mulLe _ _ _ (by simp) h1.le, (hV.regularMem _ _ h1.le).2 h1, add_zero, k.one]⟩
  have hUMem : u ∈ V.Loc β C := R.add_mem R.one_mem (R.mul_mem (algebra_map_mem_loc_of_le_one V hC hV β C κ.le) hr)
  have u0 : u ≠ 0 := fun h => by simpa [h] using (q _ hr.2.1).1
  have hUInvMem : u⁻¹ ∈ V.Loc β C := ⟨fun z hz => z.inv_upperTail_zero hC u0 ((z.val_ne_zero_iff2 hC u0 (hUMem.1 z hz)).1 fun h => by
    simpa [h, ReductionData5.ev, (q _ hr.2.1).2, Place5.val_one2 _ hC] using (g.value u hUMem).2 z hz),
    by simp [(q _ hr.2.1).1], by simp [(q _ hr.2.2).1]⟩
  refine ⟨x, hx, _, R.mul_mem hy hUInvMem, p1, ?_, e, e1, be ▸ p2, ?_⟩
  · rwa [hV.addLe _ _ _ hy.2.2 hUInvMem.2.2, hV.red_inv (q _ hr.2.2).1, (q _ hr.2.2).2, inv_one, mul_one]
  · rw [← mul_assoc, mul_inv_eq_iff_eq_mul₀ u0, he, hu, mul_add, mul_one, ← mul_assoc, ← map_mul,
      mul_div_cancel₀ _ e1]

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
