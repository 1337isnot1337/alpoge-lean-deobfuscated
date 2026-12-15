/- Reading edition
Proves that unit rows are invariant under the diagonal laws at each skeleton node. It
combines the ground structure, coordinate cover data, denominator clearing and the
reduction model properties.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem one_of_order_and_reduction : OneCriterionOfLocalData := by
  intro G hGAux hCAux hKeyIneq L Ω F _ _ _ _ _ _ t hB X b S M hM β u hu0 hu1 hu2
  have hC := G.saturated_of_lift_base
  have hR := G.degreeSub.mean L Ω t hB
  have hV := hM.toIsReductionModel
  have g1 := fun i => ((hGAux L Ω F t hB X b).2 S M.toReductionData5 hV i).2.1
  obtain ⟨hCoeffSum, hCastPow, hBetaAux, -⟩ := hCAux L Ω F t hB X b S M hM β
  obtain ⟨hKeyLower, hKeyUpper, -⟩ := hKeyIneq L Ω F t hB X b S M hM β
  obtain ⟨parPoint, hx1, hx2⟩ := hM.par β
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hu : u ≠ 0 := nz hu1
  have hx0 := nz hBetaAux
  have det_regular_of_upper : ∀ x, M.Over x β → x.OrderAtLeast3 0 u := fun x hx => .inr (hu0 x hx).ge
  have D : ∀ (γ : S.ComponentPlace) (e : Ω), M.v γ.1 u = 1 → γ.2.OrderAtLeast3 1 (M.red γ.1 u - 1) → ¬b.1 (e - 1) < 1 →
      u - algebraMap Ω F e ≠ 0 ∧ M.toReductionData5.o Ω γ.1 γ.2 (u - algebraMap Ω F e) = 0 ∧
        (b.1 e ≤ 1 → M.v γ.1 (u - algebraMap Ω F e) = 1) := by
    intro γ e h1 h2 h3
    rcases le_or_gt (b.1 e) 1 with he | he
    · obtain ⟨l, hl⟩ := hR.residue b e he
      have hOneSubNe : (1 - l : L) ≠ 0 := fun h => h3 (by rwa [← sub_eq_zero.mp h, map_one] at hl)
      have hle := (hV.ext γ.1 e).le.trans he
      have e1 : M.red γ.1 (u - algebraMap Ω F e) = algebraMap L _ (1 - l) + (M.red γ.1 u - 1) := by
        rw [hV.red_sub h1.le hle, hV.reduce_algebraMap_of_close (b.valuation_algebra_map_le_one12 l) hl, map_sub, map_one]
        ring
      have hRedProp : γ.2.OrderAtLeast3 0 (M.red γ.1 (u - algebraMap Ω F e)) :=
        e1 ▸ hC.dualSpan _ _ _ _ _ _ (γ.2.ordGe_zero_algebraMap hC.valZero _) (γ.2.bounded_mono232 zero_le_one h2)
      have r1 := γ.2.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul (a := M.red γ.1 (u - algebraMap Ω F e))
        (c := 1 - l) (by rwa [e1, add_sub_cancel_left])
      have r2 : M.red γ.1 (u - algebraMap Ω F e) ≠ 0 := fun h =>
        hOneSubNe (r1 ▸ (γ.2.val_eq_zero_iff hC hRedProp).mpr (.inl h))
      have hValNeZero12 := (hV.val_eq_one_iff_reduce_ne_zero (hV.val_sub_le_one2 h1.le hle)).mpr r2
      exact ⟨nz hValNeZero12, (hV.localOrder_eq_of_norm_one hC hR _ hValNeZero12).trans ((γ.2.val_ne_zero_iff2 hC r2 hRedProp).mp (r1 ▸ hOneSubNe)), fun _ => hValNeZero12⟩
    · have he0 : e ≠ 0 := fun h => by simp [h] at he
      refine ⟨fun h => ?_, ?_, fun h => (he.not_ge h).elim⟩
      · rw [sub_eq_zero.mp h, hV.ext] at h1
        exact he.ne' h1
      · rw [hV.localOrder_eq_of_close hC hR (g1 _) γ.2 (a := algebraMap Ω F (-e)), hV.localOrder_const hC hR _ (neg_ne_zero.mpr he0)]
        rwa [hV.ext, Valuation.map_neg, map_neg, sub_neg_eq_add, sub_add_cancel, h1]
  have two : M.v (S.other4 β).1 u = 1 ∧ (S.other4 β).2.OrderAtLeast3 1 (M.red (S.other4 β).1 u - 1) := by
    by_cases hβ : β ∈ S.nodeSupport2
    swap
    · rw [S.not_mem_branches_iff.mp hβ]
      exact ⟨hu1, hu2⟩
    have hOrderOne : M.toReductionData5.o Ω β.1 β.2 (M.par β) = 1 := (hV.localOrder_eq_of_norm_one hC hR _ hBetaAux).trans hx1
    have hOrderNegOne : M.toReductionData5.o Ω (S.other4 β).1 (S.other4 β).2 (M.par β) = -1 := by
      have := hM.branch_order_eq_sum_endpoint_orders hC hR g1 β hx0
      rw [(M.localOrder_eq_zero_iff hC hx0 parPoint.1).mpr (hKeyUpper hβ), if_pos hβ] at this
      omega
    have A : ∀ a, (∀ x, M.Over x β → x.OrderAtLeast3 0 a) → M.v β.1 a = 1 → M.toReductionData5.o Ω β.1 β.2 a = 0 →
        1 ≤ M.v (S.other4 β).1 a := by
      intro a h1 h2 h3
      by_contra hlt
      obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one
        (pos_iff_ne_zero.mpr ((map_ne_zero (M.v (S.other4 β).1)).mpr hx0)) (not_le.mp hlt)
      have hp : M.v β.1 (a ^ N) = 1 := by rw [map_pow, h2, one_pow]
      have hValIff := (hV.val_eq_one_iff_reduce_ne_zero h2.le).mp h2
      rw [hV.localOrder_eq_of_norm_one hC hR _ h2] at h3
      have e0 : β.2.order3 (M.red β.1 a ^ N) = 0 := by rw [β.2.order_pow18 hC.existence3 hValIff, h3, mul_zero]
      have e1 : M.red β.1 (a ^ N + M.par β) = M.red β.1 a ^ N + M.red β.1 (M.par β) := by
        rw [hV.mulLe _ _ _ hp.le hBetaAux.le, hV.red_pow h2.le]
      have e2 : M.red β.1 (a ^ N + M.par β) ≠ 0 := by
        intro h
        rw [e1, add_eq_zero_iff_eq_neg] at h
        rw [h, β.2.order_neg10 hC.existence3, hx1] at e0
        exact one_ne_zero e0
      have hValMpr := (hV.val_eq_one_iff_reduce_ne_zero (hV.val_add_le_one2 hp.le hBetaAux.le)).mpr e2
      have hValEq := hM.branch_order_eq_sum_endpoint_orders hC hR g1 β (nz hValMpr)
      rw [if_pos hβ, hV.localOrder_eq_of_norm_one hC hR _ hValMpr, e1, β.2.order_add_eq_left_of_lt2 hC (pow_ne_zero _ hValIff) (by omega), e0,
        hV.localOrder_eq_of_close hC hR (g1 _) _ (a := M.par β) (by rwa [add_sub_cancel_right, map_pow]), hOrderNegOne] at hValEq
      have hNormBound := M.localOrder_nonneg hC (nz hValMpr) fun x hx =>
        hC.dualSpan _ _ _ _ _ _ (x.regular_pow3 hC (h1 x hx) N) (parPoint.1 x hx)
      omega
    have ou : M.toReductionData5.o Ω β.1 β.2 u = 0 := (hV.localOrder_eq_of_norm_one hC hR _ hu1).trans (β.2.order_eq_zero_of_close_one hC hu2)
    have v2 : M.v (S.other4 β).1 u = 1 := by
      have h1 := A u det_regular_of_upper hu1 ou
      have h2 := A u⁻¹ (fun x hx => x.inv_upperTail_zero hC hu (hu0 x hx)) (by rw [map_inv₀, hu1, inv_one])
        (by rw [hV.localOrder_inv hC hR (g1 _) _ hu, ou, neg_zero])
      rw [map_inv₀] at h2
      exact le_antisymm ((one_le_inv₀ (zero_lt_one.trans_le h1)).mp h2) h1
    have hValZero := hM.branch_order_eq_sum_endpoint_orders hC hR g1 β hu
    rw [(M.localOrder_eq_zero_iff hC hu det_regular_of_upper).mpr hu0, if_pos hβ, ou, zero_add, hV.localOrder_eq_of_norm_one hC hR _ v2] at hValZero
    have s1 := (S.other4 β).2.sub_val_upperTail_one hC (a := M.red (S.other4 β).1 u) (.inr hValZero.le)
    generalize (S.other4 β).2.val (M.red (S.other4 β).1 u) = l at s1
    refine ⟨v2, ?_⟩
    by_cases hl : l = 1
    · rwa [hl, map_one] at s1
    exfalso
    obtain ⟨a0, a1, a2⟩ := D β (algebraMap L Ω l) hu1 hu2 (by
      rw [← map_one (algebraMap L Ω), ← map_sub, b.valuation_algebra_map_eq_one15 (sub_ne_zero.mpr hl)]
      exact lt_irrefl _)
    replace a2 := a2 (b.valuation_algebra_map_le_one12 l)
    have hle := (hV.ext (S.other4 β).1 _).le.trans (b.valuation_algebra_map_le_one12 l)
    rw [← hV.chartRegular, ← hV.red_sub v2.le hle] at s1
    have hUpperTail5 : ∀ x, M.Over x β → x.OrderAtLeast3 0 (u - algebraMap Ω F (algebraMap L Ω l)) := fun x hx =>
      x.bounded_sub8 hC.existence3 hC.dualSpan (det_regular_of_upper x hx) (x.ordGe_zero_algebraMap hC.valZero _)
    have a3 := le_antisymm (hV.val_sub_le_one2 v2.le hle) (A _ hUpperTail5 a2 a1)
    generalize u - algebraMap Ω F (algebraMap L Ω l) = a at *
    have hMBound16 := hM.branch_order_eq_sum_endpoint_orders hC hR g1 β a0
    have hResolved4 := s1.resolve_left ((hV.val_eq_one_iff_reduce_ne_zero a3.le).mp a3)
    rw [if_pos hβ, a1, zero_add, hV.localOrder_eq_of_norm_one hC hR _ a3] at hMBound16
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.order3 a ≠ 0 := by
      by_contra h
      have := (M.localOrder_eq_zero_iff hC a0 hUpperTail5).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    obtain ⟨m1, hmSpec⟩ := hCoeffSum y hy
    obtain ⟨d1, d2, d3⟩ := hKeyLower _ m1
    have d0 := nz d1
    have key := A (a * M.par β * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹) (fun x hx => .inr ?_)
      (by rw [map_mul, map_mul, map_inv₀, a2, hBetaAux, d1]; simp) (by
        rw [hV.localOrder_mul hC hR (g1 _) _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hV.localOrder_mul hC hR (g1 _) _ a0 hx0,
          hV.localOrder_inv hC hR (g1 _) _ d0, hV.localOrder_eq_of_norm_one hC hR _ d1, d2, hx1, a1, hOrderOne]
        rfl)
    · rw [map_mul, map_mul, map_inv₀, a3, one_mul, d3 hβ, ← div_eq_mul_inv,
        one_le_div₀ (zero_le.trans_lt (m1.2 hβ))] at key
      exact key.not_gt (m1.2 hβ)
    · rw [hC.existence3 _ _ x _ _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hC.existence3 _ _ x _ _ a0 hx0,
        x.valuation_order_inv hC.existence3 d0, hKeyUpper hβ x hx]
      have hRedProp := (hUpperTail5 x hx).resolve_left a0
      by_cases hxy : x = y
      · subst hxy
        omega
      · have r1 := parPoint.1 x hx
        have r2 := x.ordGe_zero_algebraMap hC.valZero (y.val (M.par β))
        have hValNeZero12 := (x.val_ne_zero_iff2 hC d0 (x.bounded_sub8 hC.existence3 hC.dualSpan r1 r2)).mp (by
          rw [x.val_sub18 hC r1 r2, x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul, sub_ne_zero]
          exact fun h => hxy ((hCastPow _ m1).unique ⟨hx, h⟩ ⟨hy, rfl⟩))
        omega
  refine ⟨fun x hx => ⟨hu0 x hx, ?_⟩, ?_⟩
  · by_contra h
    obtain ⟨a0, a1, -⟩ := D β _ hu1 hu2 h
    have a2 := (D (S.other4 β) _ two.1 two.2 h).2.1
    have a3 := hM.branch_order_eq_sum_endpoint_orders hC hR g1 β a0
    have hMBound16 := M.order_le_localOrder hC a0 (fun y hy => y.bounded_sub8 hC.existence3 hC.dualSpan (det_regular_of_upper y hy) (y.ordGe_zero_algebraMap hC.valZero _)) hx
    have hResolved4 := (x.sub_val_upperTail_one hC (det_regular_of_upper x hx)).resolve_left a0
    rw [a1, a2, ite_self] at a3
    omega
  · rintro _ (rfl | rfl)
    exacts [⟨hu1, hu2⟩, two]

end ArithmeticCore.ValuedFunctionFields.LocalData
