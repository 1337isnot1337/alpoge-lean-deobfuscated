/- Reading edition
Combines infinite and finite place estimates to bound the total weighted local size by a
corrected logarithmic Jacobian sum plus finite place errors.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements

noncomputable section

namespace ArithmeticCore.TangentBounds.ProjectiveTangentHeight

open NumberField ArithmeticCore.V

open Classical in
theorem val_sum_le_log_card {F B ι : Type} [Field F] [NumberField F] (size : AbsoluteValue F ℝ → ℝ)
    (mem_of_integral3 : FinitePlace F → ℝ) (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B) (b : FinitePlace F → B)
    (hinf : ∀ v : InfinitePlace F, size v.1 ≤ Real.log (v (j (a v))))
    (hfin : ∀ w : FinitePlace F, size w.1 ≤ Real.log (w (j (b w))) -
      (if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) + mem_of_integral3 w)
    (hS : (Function.support fun w : FinitePlace F => size w.1).Finite)
    (hA : (Function.support fun w : FinitePlace F => Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite)
    (hB : (Function.support mem_of_integral3).Finite) :
    ∑ v : InfinitePlace F, v.mult * size v.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
      placeLogSum j u a b + ∑ᶠ w, mem_of_integral3 w := by
  unfold placeLogSum
  have e1 : ∑ᶠ w : FinitePlace F, size w.1 = ∑ w ∈ (hS.union (hA.union hB)).toFinset, size w.1 :=
    finsum_eq_sum_of_support_subset _ (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left)
  have e2 : ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
      ∑ w ∈ (hS.union (hA.union hB)).toFinset, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) :=
    finsum_eq_sum_of_support_subset _ (by
      rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left.trans Set.subset_union_right)
  have e3 : ∑ᶠ w : FinitePlace F, mem_of_integral3 w = ∑ w ∈ (hS.union (hA.union hB)).toFinset, mem_of_integral3 w :=
    finsum_eq_sum_of_support_subset _ (by
      rw [Set.Finite.coe_toFinset]; exact Set.subset_union_right.trans Set.subset_union_right)
  have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * size v.1 ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  have h2 := Finset.sum_le_sum fun w (_ : w ∈ (hS.union (hA.union hB)).toFinset) => hfin w
  rw [Finset.sum_add_distrib] at h2
  rw [e1, e2, e3]
  linarith

end ArithmeticCore.TangentBounds.ProjectiveTangentHeight
