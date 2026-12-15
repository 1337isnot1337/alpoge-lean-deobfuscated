/- Reading edition
Normalises scalars so an affine expression in a Gauss unit z has value one and shows its
inverse is integral and weighted at a branch.
-/

import P.Arithmetic.N.NodalVanishingPredicateAlgebra

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : NodalConfiguration L} {V : ReductionData5 F S} {β : S.ComponentPlace}

theorem exists_normalizing_scalar5 {d e t : Ω} (hd : d ≠ 0) (ht : b t ≤ b e) :
    ∃ s : Ω, s ≠ 0 ∧ max (b (s * d)) (b (s * e)) = 1 ∧ b (s * t) ≤ 1 := by
  have hBdNe : b d ≠ 0 := (Valuation.ne_zero_iff b).2 hd
  by_cases h : b d ≤ b e
  · have hbe : b e ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hBdNe) h)
    have he : e ≠ 0 := (Valuation.ne_zero_iff b).1 hbe
    refine ⟨e⁻¹, inv_ne_zero he, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, inv_mul_cancel₀ hbe]
      exact max_eq_right (by rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbe), mul_one]; exact h)
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbe), mul_one]; exact ht
  · rw [not_le] at h
    refine ⟨d⁻¹, inv_ne_zero hd, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, inv_mul_cancel₀ hBdNe]
      exact max_eq_left (by rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hBdNe), mul_one]; exact h.le)
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hBdNe), mul_one]; exact ht.trans h.le

theorem val_affine_gauss {w : Valuation F ℝ≥0} {z : F} (hz : ∀ c, w (algebraMap Ω F c) = b c ∧
    w (z - algebraMap Ω F c) = max 1 (b c)) {u e : Ω} (hu : u ≠ 0) :
    w (algebraMap Ω F u * z + algebraMap Ω F e) = max (b u) (b e) := by
  have hbu : b u ≠ 0 := (Valuation.ne_zero_iff b).2 hu
  have h1 : algebraMap Ω F u * z + algebraMap Ω F e = algebraMap Ω F u * (z - algebraMap Ω F (-(e / u))) := by
    rw [map_neg, sub_neg_eq_add, mul_add, ← map_mul, mul_div_cancel₀ _ hu]
  rw [h1, map_mul, (hz u).1, (hz _).2, mul_max_of_nonneg _ _ zero_le, mul_one, Valuation.map_neg,
    map_div₀, mul_div_cancel₀ _ hbu]

theorem inv_affine_weighted (hC : FunctionFieldInputs) (hb : IsResidueSetting L b) (hV : IsReductionModel b V) {z : F}
    (hz : ∀ c, V.v β.1 (algebraMap Ω F c) = b c ∧ V.v β.1 (z - algebraMap Ω F c) = max 1 (b c))
    (hX : ¬V.IsRegular3 z β) {u e : Ω} (hu : u ≠ 0) (hMaxEqOne : max (b u) (b e) = 1) :
    V.v β.1 (algebraMap Ω F u * z + algebraMap Ω F e)⁻¹ ≤ 1 ∧
      V.IsRegular3 (algebraMap Ω F u * z + algebraMap Ω F e)⁻¹ β := by
  set w := algebraMap Ω F u * z + algebraMap Ω F e with hw
  have hw1 : V.v β.1 w = 1 := by rw [hw, val_affine_gauss hz hu, hMaxEqOne]
  have hValOne : V.v β.1 z = 1 := by simpa using (hz 0).2
  by_cases hu1 : b u < 1
  · have he : b e = 1 := by
      rcases max_choice (b u) (b e) with h | h <;> rw [h] at hMaxEqOne
      · exact absurd hMaxEqOne (ne_of_lt hu1)
      · exact hMaxEqOne
    have ht : V.Vanishes β (algebraMap Ω F u * z) :=
      vanishes_of_val_lt_one hV (by rw [map_mul, hV.ext, hValOne, mul_one]; exact hu1)
    have hreg : V.v β.1 w ≤ 1 ∧ V.IsRegular3 w β :=
      bounded_regular_add hC hV ⟨ht.1, weighted_of_vanishes ht⟩ (const_integral_and_weighted hC hb hV he.le)
    refine (unit_of_bounded_regular_not_vanishing hC hV hreg fun hvw => ?_).2.2
    have h2 := vanishes_sub hC hV hvw ht
    rw [hw, add_sub_cancel_left, vanishes_algebraMap_iff hC hb hV] at h2
    exact absurd he (ne_of_lt h2)
  · have hu' : b u = 1 := le_antisymm (hMaxEqOne ▸ le_max_left _ _) (not_lt.1 hu1)
    have hnr : ¬V.IsRegular3 w β := by
      intro hr
      apply hX
      have hz' : z = algebraMap Ω F u⁻¹ * (w + algebraMap Ω F (-e)) := by
        rw [hw, map_neg, add_neg_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
      have hbe : b (-e) ≤ 1 := by rw [Valuation.map_neg]; exact hMaxEqOne ▸ le_max_right _ _
      rw [hz']
      exact (bounded_regular_mul hC hV (const_integral_and_weighted hC hb hV (by rw [map_inv₀, hu', inv_one]))
        (bounded_regular_add hC hV ⟨hw1.le, hr⟩ (const_integral_and_weighted hC hb hV hbe))).2
    have h := vanishes_inv_of_not_weighted hC hV hw1 hnr
    exact ⟨h.1, weighted_of_vanishes h⟩

theorem affine_inverse_statement_holds : PoleFunctionChartStep := by
  intro hC hK L Ω F _ _ _ _ _ _ b S V hb hV x B p β hp π₀ hπ₀ hzx hX π hπ
  have hK' := hK L Ω F b S V hb hV
  obtain ⟨ha, ha', hPairNe⟩ := Finset.mem_offDiag.1 hπ₀
  have hd : π₀.2 - π₀.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hPairNe)
  have hz := hK'.parameterCondition β.1
  have hNotSimplex : ¬V.IsRegular3 (V.z β.1) β := by
    unfold ReductionData5.IsRegular3; rw [(hV.frame β.1).2]; exact hX
  have ht : b (π.2 - π.1) ≤ b (π₀.1 - p π) := by
    rw [Valuation.map_sub_swap b π₀.1]; exact hp.off π hπ π₀.1 ha
  obtain ⟨s, hs, hmax, hst⟩ := exists_normalizing_scalar5 (b := b) hd ht
  have hScaledNe : s * (π₀.2 - π₀.1) ≠ 0 := mul_ne_zero hs hd
  have hx : x = algebraMap Ω F (π₀.2 - π₀.1) * V.z β.1 + algebraMap Ω F π₀.1 := by
    rw [hzx, normalizedCoordinate2, mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 hd), sub_add_cancel]
  have hpr : poleFunction x p π = algebraMap Ω F (s * (π.2 - π.1)) *
      (algebraMap Ω F (s * (π₀.2 - π₀.1)) * V.z β.1 + algebraMap Ω F (s * (π₀.1 - p π)))⁻¹ := by
    have hs' : algebraMap Ω F s ≠ 0 := (_root_.map_ne_zero _).2 hs
    have h1 : algebraMap Ω F (s * (π₀.2 - π₀.1)) * V.z β.1 + algebraMap Ω F (s * (π₀.1 - p π)) =
        algebraMap Ω F s * (x - algebraMap Ω F (p π)) := by
      rw [hx]; simp only [map_mul, map_sub]; ring
    rw [h1, poleFunction, map_mul, mul_inv, div_eq_mul_inv, ← mul_assoc, mul_assoc (algebraMap Ω F s),
      mul_comm _ (algebraMap Ω F s)⁻¹, ← mul_assoc, mul_inv_cancel₀ hs', one_mul]
  rw [ReductionData5.IsRegular3, hpr]
  exact (bounded_regular_mul hC hV (const_integral_and_weighted hC hb hV hst) (inv_affine_weighted hC hb hV hz hNotSimplex hScaledNe hmax)).2

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
