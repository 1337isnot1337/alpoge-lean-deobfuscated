/- Reading edition
Proves that suitable sections with nonzero transcendental generator and specified
reduction exist, using power series height bounds and the section uniqueness hypothesis at
a place.
-/

import P.Arithmetic.P.PowerSeriesReductionGenerator

namespace ArithmeticCore.ValuedFunctionFields.Height

open Conjugation
open scoped Classical NNReal

theorem reduction_section_holds : LocalUnitSectionStep := by
  intro cl hZeroAddShift hRationalPhase co _ us L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB x
  obtain ⟨y, hy, hYMem, hYSpec⟩ := us L S hB (M.sp x)
  obtain ⟨s, hs, h1, rfl⟩ := hZeroAddShift.map_inl3 L Ω F t ht hg X b S M hM hB 3 (by omega) y hy
  obtain ⟨g1, g2, hGen⟩ := RationalPhase.gen cl hRationalPhase co ht hg hM x (by omega) hs h1
  obtain ⟨v1, -, hV1Spec⟩ := (hRationalPhase L Ω F t ht hg X b S M hM).2.2.1 (M.sp x)
  obtain ⟨h2, h3⟩ := hM.value _ _ g1
  have hCoeffNeZero : M.reduceQuotientByDerivPow X (-1) (M.gen X (M.sp x)) (M.sp x).1 ≠ 0 := (hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero v1.le).1 v1
  have s0 := ((hZeroAddShift.skel L S).2.2.1 (M.sp x)).1
  have := LocalCondition2.valuation_eq_one_of_residue_ne_zero (h3 x (M.over_sp x)) ((Place5.val_ne_zero_iff2 _ cl
    (g2 ▸ mul_ne_zero hYMem (zpow_ne_zero _ hCoeffNeZero)) h2).2 (by
      rw [Place5.order_div9 _ cl.existence3 hCoeffNeZero s0] at hV1Spec
      rw [cl.existence3 _ _ _ _ _ hYMem (pow_ne_zero _ s0), Place5.order_pow18 _ cl.existence3 s0] at hYSpec
      rw [g2, cl.existence3 _ _ _ _ _ hYMem (zpow_ne_zero _ hCoeffNeZero), Place5.order_zpow2 _ cl.existence3 hCoeffNeZero]
      push_cast at hYSpec
      omega))
  rw [(co Ω F X x _ (x.order_uniformizer cl.valNeZero)).2.2.2.2.2.2.1 _ (g1.1 x (M.over_sp x)),
    (hGen 0 (by simpa using (mem_graded_piece_iff_order_bounds cl).1 hs x)).2, map_mul, map_zpow₀, zpow_ofNat] at this
  exact ⟨s, hs, h1, this⟩

end ArithmeticCore.ValuedFunctionFields.Height
