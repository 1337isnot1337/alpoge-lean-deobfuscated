/- Reading edition
Proves a statement about reduction data at a nodal branch from closure hypotheses,
beginning by checking that the given parameter is nonzero.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem nodal_branch_statement_holds : PartnerValuationStep := by
  intro hC hK L Ω F _ _ _ _ _ _ b S V hb hV β hβ C t g g' ht
  have k := hK L Ω F b S V hb hV
  have t0 : t ≠ 0 := by rintro rfl; exact ht.2 (by simp)
  obtain ⟨u, u0, hu, u1, hShiftValLtOne⟩ : ∃ u : F, u ≠ 0 ∧ (∀ x, C x → x.order3 u = 0) ∧ V.v β.1 u = 1 ∧ V.v (S.other4 β).1 u < 1 := by
    obtain ⟨c, hc⟩ := k.scale β.1 t t0
    have c0 : c ≠ 0 := by rintro rfl; simp at hc
    have h0 : c • t ≠ 0 := smul_ne_zero c0 t0
    have h1 : ∀ x, C x → x.order3 (c • t) = 0 := fun x hx => by
      rw [Algebra.smul_def, x.order_const_mul hC.existence3 hC.valZero c0, ht.1 x hx]
    have h2 : V.v (S.other4 β).1 (c • t) ≠ 1 := fun h => ht.2 (by
      rw [← hc, k.smul, k.smul] at h
      exact (mul_left_cancel₀ (by simpa using c0) h).symm)
    rcases h2.lt_or_gt with h | h
    · exact ⟨_, h0, h1, hc, h⟩
    · exact ⟨_, inv_ne_zero h0, fun x hx => by rw [x.valuation_order_inv hC.existence3 h0, h1 x hx, neg_zero], by simp [hc],
        by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  have hLocalCriterion : ∀ a ∈ V.Loc β C, V.v (S.other4 β).1 a < 1 → V.Vanishes β a := fun a ha h =>
    (vanishes_iff_bounded_regular_eval_zero hC).2 ⟨ha.2.1, (g.value a ha).1, by
      rw [ev_eq_partner_of_germ hb g g' ha]; exact ((vanishes_iff_bounded_regular_eval_zero hC).1 (vanishes_of_val_lt_one hV h)).2.2⟩
  have hReductionUnit := (hV.val_eq_one_iff_reduce_ne_zero u1.le).1 u1
  have he := (β.2.upperTail_iff_of_ne_zero hReductionUnit).1 (hLocalCriterion u ⟨fun x hx => Or.inr (hu x hx).ge, u1.le, hShiftValLtOne.le⟩ hShiftValLtOne).2
  have p2 : 0 < V.v (S.other4 β).1 u := by simpa [pos_iff_ne_zero] using u0
  refine ⟨_, p2, fun a ha h1 => not_lt.1 fun h => ?_⟩
  obtain ⟨e, hExponentEq⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans he)
  have hReductionNeZero : V.red β.1 a ≠ 0 := fun h0 => by
    rw [h0, Place5.valuation_order_zero] at h1
    exact zero_ne_one h1
  have hp : V.v β.1 (a ^ e) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le ha.2.1
  have h2 : V.v (S.other4 β).1 (a ^ e / u) < 1 := by
    rw [map_div₀, div_lt_one₀ p2, map_pow]
    exact (pow_le_of_le_one zero_le ha.2.2 (by omega)).trans_lt h
  have h3 := (hLocalCriterion (a ^ e / u) ⟨fun x hx => ?_, by rwa [map_div₀, u1, div_one], h2.le⟩ h2).2
  · rw [hV.red_div hp u1, hV.red_pow ha.2.1, β.2.upperTail_iff_of_ne_zero (div_ne_zero (pow_ne_zero _ hReductionNeZero) hReductionUnit),
      β.2.order_div9 hC.existence3 (pow_ne_zero _ hReductionNeZero) hReductionUnit, β.2.order_pow18 hC.existence3 hReductionNeZero, h1, hExponentEq] at h3
    omega
  · simpa [div_eq_mul_inv] using x.bounded_mul67 hC.existence3 (x.regular_pow3 hC (ha.1 x hx) e) (x.inv_upperTail_zero hC u0 (hu x hx))

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
