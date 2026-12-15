/- Reading edition
Proves that a real matrix with negative off-diagonal entries and zero column sums has no
nonzero kernel vector whose entries sum to zero.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.C.CyclicTateCohomologyQuotient

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField NumberField.InfinitePlace CyclicCohomology

theorem eq_zero_of_offdiag_neg_colsum_zero {X : Type*} [Fintype X] (A : X → X → ℝ)
    (hA : ∀ i j, i ≠ j → A i j < 0) (hcol : ∀ j, ∑ i, A i j = 0) (x : X → ℝ)
    (hx : ∑ j, x j = 0) (hAx : ∀ i, ∑ j, A i j * x j = 0) : x = 0 := by
  classical
  by_contra hNonzero
  have hex : ∃ j, x j ≠ 0 := by
    by_contra h
    push Not at h
    exact hNonzero (funext h)
  have hPosExists : ∃ p, 0 < x p := by
    by_contra h
    push Not at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => h j)).1 hx
    obtain ⟨j, hj⟩ := hex
    exact hj (h0 j (Finset.mem_univ j))
  obtain ⟨p, hp⟩ := hPosExists
  have hNonposExists : ∃ q, x q ≤ 0 := by
    by_contra h
    push Not at h
    have h0 : 0 < ∑ j, x j := Finset.sum_pos (fun j _ => h j) ⟨p, Finset.mem_univ p⟩
    linarith
  obtain ⟨q, hq⟩ := hNonposExists
  have hsum : ∑ j, x j * ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j = 0 := by
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), ∑ j, A i j * x j = 0 :=
      Finset.sum_eq_zero (fun i _ => hAx i)
    rw [Finset.sum_comm] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hcpos : ∀ j, 0 < x j → 0 < ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j := by
    intro j hj
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < x i) (fun i => A i j)
    rw [hcol j] at h1
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < x i), A i j < 0 := by
      apply Finset.sum_neg
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hA i j (fun h => hi (by rw [h]; exact hj))
      · exact ⟨q, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact not_lt.2 hq⟩
    linarith
  have hNegSum : ∀ j, ¬ 0 < x j → ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j < 0 := by
    intro j hj
    apply Finset.sum_neg
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hA i j (fun h => hj (by rw [← h]; exact hi))
    · exact ⟨p, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp⟩
  have hProdNonneg : ∀ j, 0 ≤ x j * ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j := by
    intro j
    by_cases hj : 0 < x j
    · exact le_of_lt (mul_pos hj (hcpos j hj))
    · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hj) (le_of_lt (hNegSum j hj))
  have hpos : 0 < ∑ j, x j * ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j :=
    Finset.sum_pos' (fun j _ => hProdNonneg j) ⟨p, Finset.mem_univ p, mul_pos hp (hcpos p hp)⟩
  linarith

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
