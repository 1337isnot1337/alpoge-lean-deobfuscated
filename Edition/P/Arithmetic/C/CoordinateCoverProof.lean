/- Reading edition
Proves the coordinate cover step for reduction models. It uses the ground structure and
the mean value axioms over L(t) to control coordinates at every component.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem local_model_result_of_ground : CoordinateCoverStep := by
  intro G L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.saturated_of_lift_base
  have hR := G.degreeSub.mean L Ω t hB
  have hV := hM.toIsReductionModel
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have v1 : ∀ β, M.v β.1 (M.par β) = 1 := fun β => (hV.val_eq_one_iff_reduce_ne_zero (hM.par β).1.2.1).mpr fun h => by
    have := (hM.par β).2.1
    rw [h, Place5.valuation_order_zero] at this
    exact zero_ne_one this
  have v2 : ∀ β c, M.par β * M.par (S.other4 β) = algebraMap Ω F c → M.v (S.other4 β).1 (M.par β) = b.1 c := by
    intro β c h
    rw [← hV.ext (S.other4 β).1, ← h, map_mul, v1, mul_one]
  have reg : ∀ β ξ x, M.Over x β → x.OrderAtLeast3 0 (M.par β - algebraMap Ω F ξ) := fun β ξ x hx =>
    x.bounded_sub8 hC.existence3 hC.dualSpan ((hM.par β).1.1 x hx) (x.ordGe_zero_algebraMap hC.valZero _)
  have hRedCriterion : ∀ (γ : S.ComponentPlace) (a : F) (ξ : Ω), ξ ≠ 0 → M.v γ.1 (ξ⁻¹ • a) ≤ 1 → γ.2.OrderAtLeast3 1 (M.red γ.1 (ξ⁻¹ • a)) →
      M.v γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ)) = 1 ∧
        γ.2.order3 (M.red γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ))) = 0 := by
    intro γ a ξ h0 h1 h2
    have e : (-ξ⁻¹) • (a - algebraMap Ω F ξ) = 1 - ξ⁻¹ • a := by
      rw [neg_smul, smul_sub, neg_sub, Algebra.smul_def ξ⁻¹ (algebraMap Ω F ξ), ← map_mul, inv_mul_cancel₀ h0, map_one]
    have h3 : γ.2.OrderAtLeast3 1 (M.red γ.1 (1 - ξ⁻¹ • a) - 1) := by
      rw [hV.red_sub (map_one _).le h1, hV.red_one, sub_sub_cancel_left]
      exact γ.2.bounded_neg7 hC.existence3 h2
    rw [e]
    exact ⟨(hV.val_eq_one_iff_reduce_ne_zero (hV.val_sub_le_one2 (map_one _).le h1)).mpr (γ.2.ne_zero_of_close_one hC h3),
      γ.2.order_eq_zero_of_close_one hC h3⟩
  have branchOrder : ∀ β ξ (c : Ω), (β ∈ S.nodeSupport2 → M.v (S.other4 β).1 (M.par β) < b.1 ξ) →
      M.v β.1 (c • (M.par β - algebraMap Ω F ξ)) = 1 →
      M.branchOrder β (M.par β - algebraMap Ω F ξ) = β.2.order3 (M.red β.1 (c • (M.par β - algebraMap Ω F ξ))) := by
    intro β ξ c h hc
    by_cases hβ : β ∈ S.nodeSupport2
    · have hp : 0 < b.1 ξ := zero_le.trans_lt (h hβ)
      have h1 : M.v (S.other4 β).1 (ξ⁻¹ • M.par β) < 1 := by
        rw [hV.val_smul3, map_inv₀, inv_mul_lt_one₀ hp]
        exact h hβ
      obtain ⟨h2, h3⟩ := hRedCriterion (S.other4 β) (M.par β) ξ ((map_ne_zero _).mp hp.ne') h1.le
        (.inl ((hV.regularMem _ _ h1.le).mpr h1))
      have := hM.slope β _ c _ hc h2
      rwa [h3, ite_self, add_zero] at this
    · have := hM.slope β _ c c hc (by rwa [S.not_mem_branches_iff.mp hβ])
      rwa [if_neg hβ, add_zero] at this
  have small : ∀ β x, M.Over x β → b.1 (x.val (M.par β)) < 1 := by
    intro β x hx
    by_contra h
    rw [not_lt] at h
    have hp := zero_lt_one.trans_le h
    have h0 : b.1 (x.val (M.par β))⁻¹ ≤ 1 := by rwa [map_inv₀, inv_le_one₀ hp]
    obtain ⟨l, hl⟩ := hR.residue b _ h0
    obtain ⟨h2, h3⟩ := hRedCriterion β (M.par β) _ ((map_ne_zero _).mp hp.ne') (by rwa [hV.val_smul3, v1, mul_one]) (by
      rw [Algebra.smul_def, hV.addLe _ _ _ ((hV.ext _ _).le.trans h0) (v1 β).le,
        hV.reduce_algebraMap_of_close (b.valuation_algebra_map_le_one12 l) hl]
      exact zero_add (1 : ℤ) ▸ β.2.bounded_mul67 hC.existence3 (β.2.ordGe_zero_algebraMap hC.valZero l) (.inr (hM.par β).2.1.ge))
    have h4 := branchOrder β _ _ (fun hβ => by
      obtain ⟨c, -, hc, hxy⟩ := (hM.par β).2.2 hβ
      exact (v2 β c hxy).trans_lt (hc.trans_le h)) h2
    have a0 := right_ne_zero_of_smul (nz h2)
    have h5 := M.order_le_localOrder hC a0 (reg β _) hx
    have hParCase := (x.sub_val_upperTail_one hC ((hM.par β).1.1 x hx)).resolve_left a0
    omega
  intro β
  have one : ∀ ξ, M.IsAdmissibleScale b.1 β ξ → M.par β - algebraMap Ω F ξ ≠ 0 ∧ M.branchOrder β (M.par β - algebraMap Ω F ξ) = 1 := by
    intro ξ h
    have h1 : M.v β.1 (algebraMap Ω F ξ) < 1 := (hV.ext _ _).trans_lt h.1
    have h2 : M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) := by
      rw [hV.red_sub (v1 β).le h1.le, (hV.regularMem _ _ h1.le).mpr h1, sub_zero]
    have h3 := (hV.val_eq_one_iff_reduce_ne_zero (hV.val_sub_le_one2 (v1 β).le h1.le)).mpr (h2 ▸ (hV.val_eq_one_iff_reduce_ne_zero (v1 β).le).mp (v1 β))
    exact ⟨nz h3, by rw [branchOrder β ξ 1 h.2 (by rwa [one_smul]), one_smul, h2, (hM.par β).2.1]⟩
  have first : ∀ x, M.Over x β → M.IsAdmissibleScale b.1 β (x.val (M.par β)) ∧
      x.order3 (M.par β - algebraMap Ω F (x.val (M.par β))) = 1 := by
    intro x hx
    have hm : M.IsAdmissibleScale b.1 β (x.val (M.par β)) := ⟨small β x hx, fun hβ => by
      obtain ⟨c, hc0, -, hxy⟩ := (hM.par β).2.2 hβ
      have hx' := M.over_swap_iff.mpr hx
      have h1 := x.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul ((hM.par β).1.1 x hx) ((hM.par _).1.1 x hx')
      rw [hxy, x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul] at h1
      rw [v2 β c hxy, h1, map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr (left_ne_zero_of_mul (h1 ▸ hc0))))
        (small _ x hx')⟩
    obtain ⟨a0, a1⟩ := one _ hm
    exact ⟨hm, le_antisymm (a1 ▸ M.order_le_localOrder hC a0 (reg β _) hx)
      ((x.sub_val_upperTail_one hC ((hM.par β).1.1 x hx)).resolve_left a0)⟩
  refine ⟨first, fun ξ hξ => ?_, v1 β, fun hβ => ?_⟩
  · obtain ⟨a0, a1⟩ := one ξ hξ
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.order3 (M.par β - algebraMap Ω F ξ) ≠ 0 := by
      by_contra h
      have := (M.localOrder_eq_zero_iff hC a0 (reg β ξ)).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    have hRegCase := (reg β ξ y hy).resolve_left a0
    refine ⟨y, ⟨hy, y.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul (.inr (by omega))⟩, ?_⟩
    rintro x ⟨hx, rfl⟩
    by_contra hNonzero
    have x1 := (first x hx).2
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (s := {x, y}) (t := (hC.finiteSupport2 Ω F _ a0).toFinset)
      (f := fun z => if M.Over z β then z.order3 (M.par β - algebraMap Ω F (x.val (M.par β))) else 0)
      (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp [x1]
        · simpa [Finset.mem_singleton.mp hz] using hy0)
      fun z _ _ => M.term_nonneg_of_regular (reg β _) a0 z
    rw [← M.localOrder_eq_support_sum hC β a0, Finset.sum_pair hNonzero, if_pos hx, if_pos hy] at hs
    omega
  · obtain ⟨c, hc0, hc, hxy⟩ := (hM.par β).2.2 hβ
    have h1 := v2 (S.other4 β) c (by rwa [S.mapEq, mul_comm])
    unfold GaussianRayAgreement.branchLength
    rw [h1, v2 β c hxy]
    exact ⟨(negLog_pos_iff ((map_ne_zero _).mpr hc0)).mpr hc, rfl⟩

end ArithmeticCore.ValuedFunctionFields.LocalData
