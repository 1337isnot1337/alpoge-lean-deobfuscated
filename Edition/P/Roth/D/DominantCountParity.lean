/- Reading edition
Proves that a dominant set containing a real maximal root and a nonreal root of maximal
degree has size at least three times degree plus three, with matching parity.
-/

import P.Roth.C.ClassificationProofPlanStatements

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem mem_dominantIndices_of_eq {i : Fin s}
    (hi : β i = (dominantModulus2 β : ℂ)) : i ∈ maximalModulusIndices β := by
  have hρ : 0 ≤ dominantModulus2 β := NNReal.coe_nonneg _
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]

theorem conj_ne_self_of_dominant_ne (hinj : Function.Injective β)
    (hq : hasNondegenerateBases β) {i₀ i : Fin s} (hi₀ : β i₀ = (dominantModulus2 β : ℂ))
    (hi : i ∈ maximalModulusIndices β) (hNonzero : i ≠ i₀) : starRingEnd ℂ (β i) ≠ β i := by
  intro h
  have hρ : (dominantModulus2 β : ℂ) ≠ 0 := hi₀ ▸ hq.1 i₀
  have hnorm : ‖β i‖ = dominantModulus2 β := (Finset.mem_filter.1 hi).2
  have hNormNonneg : 0 ≤ dominantModulus2 β := hnorm ▸ norm_nonneg _
  have hImZero : (β i).im = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    linarith
  have hx : β i = ((β i).re : ℂ) := Complex.ext (by simp) (by simp [hImZero])
  rw [hx, Complex.norm_real, Real.norm_eq_abs] at hnorm
  rcases (abs_eq hNormNonneg).1 hnorm with h1 | h1
  · exact hNonzero (hinj (by rw [hx, hi₀, h1]))
  · refine hq.2 i i₀ hNonzero 2 two_pos ?_
    rw [hx, hi₀, h1, Complex.ofReal_neg, neg_div, div_self hρ]
    norm_num

theorem dominantCount_lower_and_parity (hinj : Function.Injective β)
    (hq : hasNondegenerateBases β)
    (hConjClosed : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (dominantModulus2 β : ℂ))
    (hDegMaxAtI : (Q i₀).natDegree = maximalDominantDegree β Q) (hj : j ∈ maximalModulusIndices β)
    (hBetaNeModulus : β j ≠ (dominantModulus2 β : ℂ)) (hjSpec5 : (Q j).natDegree = maximalDominantDegree β Q) :
    3 * maximalDominantDegree β Q + 3 ≤ dominantMultiplicitySum β Q ∧
      Even (dominantMultiplicitySum β Q - (maximalDominantDegree β Q + 1)) := by
  classical
  choose g hg using hConjClosed
  set T := (maximalModulusIndices β).erase i₀
  have hDegPerm : ∀ i, (Q (g i)).natDegree = (Q i).natDegree := fun i => by
    rw [(hg i).2]
    exact natDegree_map_eq_of_injective (starRingEnd ℂ).injective _
  have hgg : ∀ i, g (g i) = i := fun i => hinj (by rw [(hg _).1, (hg i).1]; simp)
  have hmem : ∀ i ∈ T, g i ∈ T := by
    intro i hi
    obtain ⟨hNonzero, hiMemS⟩ := Finset.mem_erase.1 hi
    refine Finset.mem_erase.2 ⟨fun h => hNonzero (hinj ?_), ?_⟩
    · have h1 : starRingEnd ℂ (β i) = β i₀ := by rw [← (hg i).1, h]
      have h2 := congrArg (starRingEnd ℂ) h1
      rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
      rw [h2, hi₀]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [(hg i).1, Complex.norm_conj]
      exact (Finset.mem_filter.1 hiMemS).2
  have hfix : ∀ i ∈ T, g i ≠ i := by
    intro i hi h
    obtain ⟨hNonzero, hiMemS⟩ := Finset.mem_erase.1 hi
    exact conj_ne_self_of_dominant_ne hinj hq hi₀ hiMemS hNonzero (by rw [← (hg i).1, h])
  have hI0Mem : i₀ ∈ maximalModulusIndices β := mem_dominantIndices_of_eq hi₀
  have hsplit : dominantMultiplicitySum β Q = ((Q i₀).natDegree + 1) + ∑ i ∈ T, ((Q i).natDegree + 1) :=
    (Finset.add_sum_erase _ _ hI0Mem).symm
  have hJMem : j ∈ T := Finset.mem_erase.2 ⟨fun h => hBetaNeModulus (h ▸ hi₀), hj⟩
  have hTwoDegLeSum : 2 * (maximalDominantDegree β Q + 1) ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := by
    have hsub : ({j, g j} : Finset (Fin s)) ⊆ T := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hJMem
      · rw [Finset.mem_singleton.1 hi]; exact hmem j hJMem
    calc 2 * (maximalDominantDegree β Q + 1)
        = ∑ i ∈ ({j, g j} : Finset (Fin s)), ((Q i).natDegree + 1) := by
          rw [Finset.sum_pair (hfix j hJMem).symm, hDegPerm, hjSpec5]; ring
      _ ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := Finset.sum_le_sum_of_subset hsub
  have heven : Even (∑ i ∈ T, ((Q i).natDegree + 1)) := by
    rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
    refine Finset.sum_involution (fun i _ => g i) (fun i _ => ?_) (fun i hi _ => hfix i hi)
      (fun i hi => hmem i hi) (fun i _ => hgg i)
    rw [hDegPerm]
    exact CharTwo.add_self_eq_zero _
  rw [hsplit, hDegMaxAtI]
  refine ⟨by omega, ?_⟩
  rwa [Nat.add_sub_cancel_left]

theorem critical_count_from_canonical : CriticalCountFromCanonical := by
  intro hcan hRoot hTwoDegLeSum k H a u hrec r hr s β Q hForm hs hst hLogD
  obtain ⟨-, hq, hConjClosed⟩ := hcan k H a u hrec r hr s β Q hForm
  obtain ⟨i₀, hi₀, hDegMaxAtI⟩ := hRoot k H a u hrec r hr s β Q hForm hs hLogD
  obtain ⟨he, j, hj, hBetaNeModulus, hjSpec5⟩ := hTwoDegLeSum k H a u hrec r hr s β Q hForm hs hst hLogD
  obtain ⟨witness, t, ht⟩ :=
    dominantCount_lower_and_parity hForm.1 hq hConjClosed hi₀ hDegMaxAtI hj hBetaNeModulus hjSpec5
  omega

end ArithmeticCore.Roth2.Positivity2
