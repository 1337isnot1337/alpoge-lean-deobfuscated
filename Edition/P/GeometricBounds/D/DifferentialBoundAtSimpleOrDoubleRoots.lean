/- Reading edition
Bounds dx/y by a logarithmic derivative when x is integral, two is a unit and some
derivative of order at most two evaluates to a unit.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

theorem aeval_int_mem_subring2 {L : Type} [Field L] (S : Subring L) (p : ℤ[X]) (x : L)
    (hx : x ∈ S) : aeval x p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using S.add_mem hp hq
  | monomial n a _ =>
    simpa using S.mul_mem (intCast_mem S a) (S.pow_mem hx (n + 1))

theorem divisorial_bound_of_unit_derivative : LogDerivativeBoundOfLocalUnitDerivative := by
  intro L _ D O G x y hx hy hG h2 ⟨i, hi, hYInClosure⟩
  have hxClosure : x ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have hYClosure : y ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have hAevalMem : ∀ p : ℤ[X], aeval x p ∈ Subfield.closure ({x, y} : Set L) := fun p =>
    aeval_int_mem_subring2 (Subfield.closure _).toSubring p x hxClosure
  have hint : ∀ p : ℤ[X], O.valuation (aeval x p) ≤ 1 := fun p =>
    (O.valuation_le_one_iff _).2 (aeval_int_mem_subring2 O.toSubring p x hx)
  have hvy : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hy1 : O.valuation y ≤ 1 := by
    have : O.valuation y ^ 2 ≤ 1 := by rw [← map_pow, hG]; exact hint G
    exact (pow_le_one_iff two_ne_zero).1 this
  have hDerivRelation : 2 * y * D y = aeval x (derivative G) * D x := by
    have := congrArg D hG
    rw [Derivation.leibniz_pow, Derivation.map_aeval] at this
    simp only [smul_eq_mul, nsmul_eq_mul] at this
    norm_num at this
    linear_combination this
  by_cases hZero54 : D x = 0
  · exact ⟨x, hxClosure, by simp [hZero54]⟩
  by_cases hc : O.valuation y ≤ O.valuation (aeval x (derivative G))
  · refine ⟨y, hYClosure, ?_⟩
    have hTwoNeZero : (2 : L) ≠ 0 := by
      intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
    have e1 : D y / y = aeval x (derivative G) * D x / (2 * (y * y)) := by
      rw [← hDerivRelation]; field_simp
    have e2 : 1 / y * D x = D x * y / (y * y) := by field_simp
    simp only [e1, e2, map_div₀, map_mul, h2, one_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left ?_ _
    rw [mul_comm (O.valuation (aeval x (derivative G)))]
    exact mul_le_mul_right hc _
  push Not at hc
  rcases i with _ | _ | _ | i
  · simp only [Function.iterate_zero, id] at hYInClosure
    have hValYOne : O.valuation y = 1 := by
      refine le_antisymm hy1 ?_
      by_contra hlt
      push Not at hlt
      have : O.valuation y ^ 2 < 1 := pow_lt_one' hlt two_ne_zero
      rw [← map_pow, hG, hYInClosure] at this
      exact lt_irrefl 1 this
    refine ⟨x, hxClosure, ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl; exact hZero54 (map_zero D)
    have hvx : 0 < O.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
    rw [map_mul, one_div, map_inv₀, hValYOne, inv_one, one_mul, map_div₀, le_div_iff₀ hvx]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at hYInClosure
    exact absurd (hc.trans_le hy1) (by rw [hYInClosure]; exact lt_irrefl 1)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at hYInClosure
    have hDerivD : D (aeval x (derivative G)) = aeval x (derivative (derivative G)) * D x := by
      rw [Derivation.map_aeval, smul_eq_mul]
    have hSecondDerivNeZero : aeval x (derivative (derivative G)) ≠ 0 := by
      intro h'; rw [h', map_zero] at hYInClosure; exact zero_ne_one hYInClosure
    have hg0 : aeval x (derivative G) ≠ 0 := by
      intro h; apply hZero54
      have : aeval x (derivative (derivative G)) * D x = 0 := by rw [← hDerivD, h, map_zero]
      exact (mul_eq_zero.1 this).resolve_left hSecondDerivNeZero
    have hValDerivPos : 0 < O.valuation (aeval x (derivative G)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)
    refine ⟨aeval x (derivative G), hAevalMem _, ?_⟩
    simp only [hDerivD, map_div₀, map_mul, hYInClosure, one_mul, one_div, map_inv₀]
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_right ((inv_le_inv₀ (zero_lt_iff.2 hvy) hValDerivPos).2 hc.le) _
  · omega

end ArithmeticCore.MilnorWood2.Algebra3
