/- Reading edition
Establishes a valuation criterion using families of nonzero field elements whose
valuations are pairwise distinct.
-/

import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal

theorem independence_of_distinct_valuations : DistinctValuesIndependentStep := by
  intro F M _ _ _ v hvSpec
  have key : ∀ (ι : Type) (f : ι → M), (∀ i, f i ≠ 0) → Function.Injective (fun i => v (f i)) →
      LinearIndependent F f := fun ι f h0 hi => by
    classical
    rw [linearIndependent_iff']
    intro s g hs
    by_contra hn
    push Not at hn
    obtain ⟨j, hj, hm⟩ := (s.filter fun i => g i ≠ 0).exists_max_image (fun i => v (f i))
      (let ⟨i, hi, h⟩ := hn; ⟨i, Finset.mem_filter.2 ⟨hi, h⟩⟩)
    obtain ⟨hjs, hg⟩ := Finset.mem_filter.1 hj
    have hValSmul : ∀ i, g i ≠ 0 → v (g i • f i) = v (f i) := fun i h => by rw [Algebra.smul_def, map_mul, hvSpec _ h, one_mul]
    have hj0 : v (f j) ≠ 0 := (map_ne_zero v).2 (h0 j)
    have hlt : v (∑ i ∈ s.erase j, g i • f i) < v (g j • f j) := by
      rw [hValSmul j hg]
      refine v.map_sum_lt hj0 fun i hi' => ?_
      by_cases h : g i = 0
      · simpa [h] using pos_iff_ne_zero.2 hj0
      · rw [hValSmul i h]
        exact lt_of_le_of_ne (hm i (Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hi', h⟩))
          fun e => Finset.ne_of_mem_erase hi' (hi e)
    have := v.map_add_eq_of_lt_left hlt
    rw [Finset.add_sum_erase s (fun i => g i • f i) hjs, hs, map_zero, hValSmul j hg] at this
    exact hj0 this.symm
  refine ⟨key, fun z hz ⟨p, hp, h⟩ => by_contra fun hn => hp ?_⟩
  have hl := key ℕ (fun n => z ^ n) (fun n => pow_ne_zero n hz) fun i j e => by
    simp only [map_pow] at e
    exact pow_right_injective₀ (pos_iff_ne_zero.2 ((map_ne_zero v).2 hz)) hn e
  rw [Polynomial.aeval_eq_sum_range] at h
  ext n
  by_cases hn : n < p.natDegree + 1
  · exact linearIndependent_iff'.1 hl _ _ h n (Finset.mem_range.2 hn)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
