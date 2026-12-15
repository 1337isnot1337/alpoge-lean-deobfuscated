/- Reading edition
Proves the split reduction step for a reduction model at each skeleton node. It starts
from the ground structure, coordinate cover data, Laurent parametrizations and value
bounds.
-/

import P.Arithmetic.H.HasValueStepProof

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem split_of_bounded_parameter_expansion : SplitStatement := by
  intro G hForm hBound hHeightBounds L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.saturated_of_lift_base
  have hV := hM.toIsReductionModel
  let A := M.ring hC β
  have hx : M.par β ∈ A := (hM.par β).1
  have hy : M.par (S.other4 β) ∈ A := (M.mem_coordinateRing_criterion hC β).mpr (M.local_ring_swap_eq β ▸ (hM.par _).1)
  have hIntMem : ∀ e, b.1 e ≤ 1 → algebraMap Ω F e ∈ A := fun e => M.algebraMap_mem_ring_of_le_one hC hV β
  obtain ⟨hHeight, val⟩ := hHeightBounds L Ω F t hB X b S M hM β
  have le : ∀ x, M.Over x β → ∀ f ∈ A, b.1 (x.val f) ≤ 1 := fun x hx f hf => by
    simpa using b.1.map_add_le ((val f hf).2 x hx).le (b.valuation_algebra_map_le_one12 (β.2.val (M.red β.1 f)))
  have step : ∀ x, M.Over x β → ∀ (N : ℕ), ∀ a ∈ A, ∃ e, b.1 e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, ∃ d, ∃ u ∈ A,
      b.1 d ≤ max (b.1 (x.val (M.par β))) (b.1 (x.val (M.par (S.other4 β)))) ^ N ∧
      a = algebraMap Ω F e + M.par β * a' + M.par (S.other4 β) * a'' + algebraMap Ω F d * u := by
    intro x h N a ha
    have hMul := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (hf.1 x h) (hg.1 x h)
    have va := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul (hf.1 x h) (hg.1 x h)
    have hOrder := x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul
    induction N with
    | zero => exact ⟨0, by simp, 0, A.zero_mem, 0, A.zero_mem, 1, a, ha, by simp, by simp⟩
    | succ N ih =>
      obtain ⟨e, he, a', h1, a'', h2, d, v, hV2, hd, rfl⟩ := ih
      have d1 := hd.trans (pow_le_one' (max_le (le x h _ hx) (le x h _ hy)) N)
      have c1 := hIntMem _ (le x h v hV2)
      obtain ⟨n, r, c, c', u, hr, hc, hu, e1⟩ := hBound L Ω F t hB X b S M hM β _ (A.sub_mem hV2 c1)
      obtain ⟨p, hp, q, hq, e2⟩ := sum_pow_eq_par_mul_add hC hM β n hc A hx hy hIntMem
      rw [e2, ← Algebra.algebraMap_eq_smul_one] at e1
      have s1 := A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)
      have hValEq := congrArg x.val e1
      rw [x.val_sub18 hC (hV2.1 x h) (c1.1 x h), hOrder, sub_self, hMul _ (A.add_mem (hIntMem r hr) s1) _ hu.mem_coordinateRing,
        va _ (hIntMem r hr) _ s1, va _ (A.mul_mem hx hp) _ (A.mul_mem hy hq), hMul _ hx _ hp, hMul _ hy _ hq, hOrder,
        zero_eq_mul, add_eq_zero_iff_eq_neg] at hValEq
      refine ⟨e + d * x.val v, b.1.map_add_le he (map_mul b.1 _ _ ▸ mul_le_one' d1 (le x h v hV2)), _,
        A.add_mem h1 (A.mul_mem (hIntMem d d1) (A.mul_mem hp hu.mem_coordinateRing)), _,
        A.add_mem h2 (A.mul_mem (hIntMem d d1) (A.mul_mem hq hu.mem_coordinateRing)), d * r, u, hu.mem_coordinateRing, ?_, ?_⟩
      · rw [map_mul, pow_succ, hValEq.resolve_right fun h0 => by simpa [h0] using (hu.1 x h).2, Valuation.map_neg]
        exact mul_le_mul' hd (b.1.map_add_le
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h p hp)).trans (le_max_left _ _))
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h q hq)).trans (le_max_right _ _)))
      · rw [map_add, map_mul, map_mul]
        linear_combination algebraMap Ω F d * e1
  refine ⟨⟨A, rfl⟩, fun a ha => ?_⟩
  by_cases hβ : β ∈ S.nodeSupport2
  · obtain ⟨x, h⟩ := hHeight
    obtain ⟨c, c0, -, hxy⟩ := (hM.par β).2.2 hβ
    have cp : 0 < b.1 c := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr c0)
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one cp (max_lt ((hForm L Ω F t hB X b S M hM β).1 x h).1.1
      ((hForm L Ω F t hB X b S M hM _).1 x (M.over_swap_iff.mpr h)).1.1)
    obtain ⟨e, he, a', h1, a'', h2, d, u, hu, hd, rfl⟩ := step x h N a ha
    refine ⟨e, he, a', h1, _, A.add_mem h2 (A.mul_mem hx (A.mul_mem (hIntMem (d / c) ?_) hu)), ?_⟩
    · rw [map_div₀, div_le_one₀ cp]
      exact hd.trans hN.le
    · rw [← mul_div_cancel₀ d c0, map_mul, mul_div_cancel₀ d c0, ← hxy]
      ring
  · obtain ⟨x, ⟨h, h0⟩, -⟩ := (hForm L Ω F t hB X b S M hM β).2.1 0 ⟨by simp, fun h => (hβ h).elim⟩
    obtain ⟨e, he, a', h1, a'', h2, d, u, -, hd, rfl⟩ := step x h 1 a ha
    rw [S.not_mem_branches_iff.mp hβ, h0] at hd
    exact ⟨e, he, a', h1, a'', h2, by simp [show d = 0 by simpa using hd]⟩

end ArithmeticCore.ValuedFunctionFields.LocalData
