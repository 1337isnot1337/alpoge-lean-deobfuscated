/- Reading edition
Proves the denominator clearing step at each node of a reduction model. It relies on the
ground structure, coordinate cover data and coefficient extraction from monomial sums.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem branch_result_of_coordinate_cover : CommonDenominatorStep := by
  intro G hLiftBase L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.saturated_of_lift_base
  have hV := hM.toIsReductionModel
  obtain ⟨hCoeffSum, hCastPow, hBetaAux, -⟩ := hLiftBase L Ω F t hB X b S M hM β
  have A : ∀ ξ, M.IsAdmissibleScale b.1 β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 := fun ξ h => by
    rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hV.ext, hBetaAux]; exact h.1), hBetaAux]
  refine ⟨fun ξ h => ⟨A ξ h, (hV.red_eq_red_iff (A ξ h).le hBetaAux.le).mpr ?_, fun hβ => ?_⟩, fun hβ x hx => ?_, fun a ha => ?_⟩
  · rw [sub_sub_cancel_left, Valuation.map_neg, hV.ext]
    exact h.1
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hV.ext]; exact h.2 hβ), hV.ext]
  · refine (x.val_ne_zero_iff2 hC (fun h => by simp [h] at hBetaAux) ((hM.par β).1.1 x hx)).mp fun h => ?_
    simpa [h] using (hCoeffSum x hx).1.2 hβ
  let Z := (hC.finiteSupport2 Ω F a ha).toFinset.filter (M.Over · β)
  let m : Ω →₀ ℤ := ∑ y ∈ Z, Finsupp.single (y.val (M.par β)) (y.order3 a)
  have m1 : ∀ ξ ∈ m.support, M.IsAdmissibleScale b.1 β ξ := fun ξ hξ => by
    obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hξ)
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset h) ▸ (hCoeffSum y (Finset.mem_filter.mp hy).2).1
  refine ⟨m, m1, fun x hx => ?_⟩
  have hApplyEq : x.order3 a = m (x.val (M.par β)) := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single x, Finsupp.single_eq_same]
    · exact fun y hy hSingleNe => Finsupp.single_eq_of_ne fun h =>
        hSingleNe ((hCastPow _ (hCoeffSum x hx).1).unique ⟨(Finset.mem_filter.mp hy).2, h.symm⟩ ⟨hx, rfl⟩)
    · intro h
      rw [Finsupp.single_eq_same]
      simpa [Z, hx] using h
  have B : ∀ s ⊆ m.support, x.order3 (∏ ξ ∈ s, (M.par β - algebraMap Ω F ξ) ^ m ξ) =
      ∑ ξ ∈ s, if x.val (M.par β) = ξ then m ξ else 0 := by
    have d0 : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by simpa [h] using A ξ (m1 ξ hξ)
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using x.order_one13 hC.existence3
    | insert ξ s hξ ih =>
      have hs' := (Finset.subset_insert ξ s).trans hs
      have d1 := d0 ξ (hs (Finset.mem_insert_self ξ s))
      rw [Finset.prod_insert hξ, Finset.sum_insert hξ, hC.existence3 _ _ x _ _ (zpow_ne_zero _ d1)
        (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero _ (d0 η (hs' hη))), ih hs', x.order_zpow2 hC.existence3 d1]
      congr 1
      split_ifs with h
      · rw [← h, (hCoeffSum x hx).2, mul_one]
      · have r1 := (hM.par β).1.1 x hx
        have r2 := x.ordGe_zero_algebraMap hC.valZero ξ
        rw [(x.val_ne_zero_iff2 hC d1 (x.bounded_sub8 hC.existence3 hC.dualSpan r1 r2)).mp, mul_zero]
        rwa [x.val_sub18 hC r1 r2, x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul, sub_ne_zero]
  refine ⟨hApplyEq, (B _ subset_rfl).trans ?_⟩
  rw [Finset.sum_ite_eq, hApplyEq]
  split_ifs with h
  exacts [rfl, (Finsupp.notMem_support_iff.mp h).symm]

end ArithmeticCore.ValuedFunctionFields.LocalData
