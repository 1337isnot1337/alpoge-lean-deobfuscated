/- Reading edition
Derives a slope type bound for interpolating functions at two points using the
inequalities one at most a certain interpolant and three at most a power of two of it.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem interpolation_slope_bound : NodeLocalRingStep := by
  intro hC hK hD L Ω F _ _ _ _ _ _ b S V hb hV β hβ C g g' a ha a' ha' hOneLeIOne s2 hThreeLePow s1 r hr
  have k := hK L Ω F b S V hb hV
  have hRedNeZero : V.red β.1 a ≠ 0 := fun h0 => by rw [h0, Place5.valuation_order_zero] at hOneLeIOne; exact zero_ne_one hOneLeIOne
  have ra' : V.red (S.other4 β).1 a' ≠ 0 := fun h0 => by rw [h0, Place5.valuation_order_zero] at hThreeLePow; exact zero_ne_one hThreeLePow
  have hu : a + a' ∈ V.Loc β C := (locSubring V hC β C).add_mem ha ha'
  have e1 : V.red β.1 (a + a') = V.red β.1 a := by
    rw [hV.mulLe _ _ _ ha.2.1 ha'.2.1, (hV.regularMem _ _ s1.le).2 s1, add_zero]
  have e2 : V.red (S.other4 β).1 (a + a') = V.red (S.other4 β).1 a' := by
    rw [hV.mulLe _ _ _ ha.2.2 ha'.2.2, (hV.regularMem _ _ s2.le).2 s2, zero_add]
  have u1 := (hV.val_eq_one_iff_reduce_ne_zero hu.2.1).2 (e1 ▸ hRedNeZero)
  have hValid := (hV.val_eq_one_iff_reduce_ne_zero hu.2.2).2 (e2 ▸ ra')
  have u0 : a + a' ≠ 0 := fun h => by simp [h] at u1
  have hs := g.slope _ u0
  rw [if_pos hβ, k.reduceUnit β _ 1 (by simpa using u1), k.reduceUnit (S.other4 β) _ 1 (by simpa using hValid), one_smul, e1, e2, hOneLeIOne,
    hThreeLePow] at hs
  obtain ⟨c, c0, hc⟩ := hD Ω F C (a + a') 2 ![r, 1, a] u0 (fun x hx => ⟨hu.1 x hx, fun j => by
    fin_cases j
    exacts [hr.1 x hx, (locSubring V hC β C).one_mem.1 x hx, ha.1 x hx]⟩) hs
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => b (c j)) Finset.univ_nonempty
  have hbPos : 0 < b (c j) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 c0
    exact lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hi) (hj i (Finset.mem_univ _))
  have le : ∀ i, b (c i / c j) ≤ 1 := fun i => by rw [map_div₀]; exact (div_le_one₀ hbPos).2 (hj i (Finset.mem_univ _))
  have one : ∃ i, b (c i / c j) = 1 := ⟨j, by rw [map_div₀, div_self hbPos.ne']⟩
  have hc' : ∀ x, C x → x.OrderAtLeast3 0 ((algebraMap Ω F (c 0 / c j) * r + algebraMap Ω F (c 1 / c j) +
      algebraMap Ω F (c 2 / c j) * a) / (a + a')) := fun x hx => by
    have := x.bounded_mul67 hC.existence3 (x.ordGe_zero_algebraMap hC.valZero (c j)⁻¹) (hc x hx)
    rw [add_zero] at this
    convert this using 1
    rw [Fin.sum_univ_three]
    simp only [Algebra.smul_def, map_div₀, map_inv₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have cm := fun i => algebra_map_mem_loc_of_le_one V hC hV β C (le i)
  obtain ⟨d, hd⟩ : ∃ d : Fin 3 → Ω, ∀ i, c i / c j = d i := ⟨_, fun _ => rfl⟩
  simp only [hd] at le one hc' cm
  set N := algebraMap Ω F (d 0) * r + algebraMap Ω F (d 1) + algebraMap Ω F (d 2) * a with hN
  let R := locSubring V hC β C
  have hNMem : N ∈ V.Loc β C := R.add_mem (R.add_mem (R.mul_mem (cm 0) hr) (cm 1)) (R.mul_mem (cm 2) ha)
  have hr' : N / (a + a') ∈ V.Loc β C :=
    ⟨hc', by rw [map_div₀, u1, div_one]; exact hNMem.2.1, by rw [map_div₀, hValid, div_one]; exact hNMem.2.2⟩
  have hq : (a + a') * (N / (a + a')) = N := mul_div_cancel₀ _ u0
  generalize N / (a + a') = q at hr' hq
  rcases (le 0).lt_or_eq with h | h
  · exfalso
    have hMulLtOne : ∀ (i) (y z : F), V.v i y < 1 → V.v i z ≤ 1 → V.v i (y * z) < 1 := fun i y z h1 h2 => by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h2
    have l1 := hMulLtOne β.1 _ r (by rwa [hV.ext]) hr.2.1
    have hScale := hMulLtOne (S.other4 β).1 _ r (by rwa [hV.ext]) hr.2.2
    have hScaleTwo := hMulLtOne _ _ _ s2 (cm 2).2.2
    have hBase := vanishes_mul_integral hC hV (β := S.other4 β) ⟨hu.2.2, Or.inr (e2 ▸ hThreeLePow.ge)⟩ hr'.2.2 (g'.value q (by rwa [loc_partner_eq])).1
    have m : b (d 1) < 1 := (vanishes_algebraMap_iff (β := S.other4 β) hC hb hV).1 (by
      convert vanishes_sub hC hV (vanishes_sub hC hV hBase (vanishes_of_val_lt_one hV hScale)) (vanishes_of_val_lt_one hV hScaleTwo) using 1
      rw [hq, hN]; ring)
    have hqLtOne : V.v (S.other4 β).1 q < 1 := by
      have := Valuation.map_add_lt _ (Valuation.map_add_lt _ hScale ((hV.ext _ _).trans_lt m)) hScaleTwo
      rwa [mul_comm a, ← hN, ← hq, map_mul, hValid, one_mul] at this
    have hqSpec : V.Vanishes β q := (vanishes_iff_bounded_regular_eval_zero hC).2 ⟨hr'.2.1, (g.value q hr').1, by
      rw [ev_eq_partner_of_germ hb g g' hr']; exact ((vanishes_iff_bounded_regular_eval_zero hC).1 (vanishes_of_val_lt_one hV hqLtOne)).2.2⟩
    have hSubLtOne : V.v β.1 (q - algebraMap Ω F (d 2)) < 1 := by
      have := Valuation.map_sub_lt _ (Valuation.map_add_lt _ l1 ((hV.ext _ _).trans_lt m)) (hMulLtOne _ _ _ s1 (cm 2).2.1)
      have hLinComb : algebraMap Ω F (d 0) * r + algebraMap Ω F (d 1) - a' * algebraMap Ω F (d 2) =
          (a + a') * (q - algebraMap Ω F (d 2)) := by rw [mul_sub, hq, hN]; ring
      rwa [hLinComb, map_mul, u1, one_mul] at this
    have n : b (d 2) < 1 := (vanishes_algebraMap_iff (β := β) hC hb hV).1 (by simpa using vanishes_sub hC hV hqSpec (vanishes_of_val_lt_one hV hSubLtOne))
    obtain ⟨i, hi⟩ := one
    fin_cases i
    exacts [h.ne hi, m.ne hi, n.ne hi]
  · have d0 : algebraMap Ω F (d 0) ≠ 0 := (_root_.map_ne_zero _).2 fun h0 => by simp [h0] at h
    have im := algebra_map_mem_loc_of_le_one V hC hV β C (c := (d 0)⁻¹) (by simp [h])
    refine ⟨-(d 1) / d 0, by simpa [h] using le 1, _, R.mul_mem (R.sub_mem hr' (cm 2)) im, _, R.mul_mem hr' im, ?_⟩
    simp only [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -hq - hN

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
