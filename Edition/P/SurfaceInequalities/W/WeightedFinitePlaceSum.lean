/- Reading edition
Proves a statement about number fields by introducing a weighted function on finite
places, combining residue counts with digit indices and a scaled correction term.
-/

import P.SurfaceInequalities.C.CoreBoundStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4
open scoped Classical

theorem weighted_finite_place_sum_bound : LayoutSizeReduction := by
  intro L F _ _ _ E _ _ _ P T D R n χ a hn hχ
  set φ : FinitePlace F → ℝ := fun l =>
    (R l : ℝ) * logAbsNorm l + χ * (P.ramificationIndex l - Real.log (l (n : F))) with hφ
  have hLData := L.not_dvd_different_of_not_mem F P
  have hPlainN := (L.plain F).2.2.2.2 n hn
  have hRs : (Function.support fun l : FinitePlace F => (R l : ℝ) * logAbsNorm l).Finite := by
    refine R.support.finite_toSet.subset ?_
    intro l hl
    by_contra h
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
    exact hl (by simp [h])
  have hdiff : (Function.support fun l : FinitePlace F =>
      P.ramificationIndex l - Real.log (l (n : F))).Finite := by
    refine (hLData.1.union hPlainN.1).subset ?_
    intro l hl
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hl (by simp [h.1, h.2])
  have hSuppFinite : (Function.support fun l : FinitePlace F =>
      χ * (P.ramificationIndex l - Real.log (l (n : F)))).Finite :=
    hdiff.subset (Function.support_mul_subset_right _ _)
  have hPhiFinite : (Function.support φ).Finite := by
    refine (hRs.union hSuppFinite).subset ?_
    exact Function.support_add _ _
  obtain ⟨y, hyi, hyf⟩ := (L.plain E).1 T (fun _ => a) (fun v => D.t v * φ (D.fin v))
  refine ⟨y, ?_, hyi, hyf, ?_⟩
  · have hsub : (Function.support fun v => y (T.fin v)) ⊆ D.fin ⁻¹' Function.support φ := by
      intro v hvSupp
      simp only [Function.mem_support, hyf] at hvSupp
      simp only [Set.mem_preimage, Function.mem_support]
      intro h0
      exact hvSupp (by rw [h0, mul_zero])
    exact (hPhiFinite.preimage' fun l _ => D.fibre l).subset hsub
  · have hsum : ∑ᶠ l, φ l = R.sum (fun l k => (k : ℝ) * logAbsNorm l) +
        χ * (∑ᶠ l, P.ramificationIndex l - ∑ᶠ l : FinitePlace F, Real.log (l (n : F))) := by
      rw [hφ, finsum_add_distrib hRs hSuppFinite, ← mul_finsum, finsum_sub_distrib hLData.1 hPlainN.1]
      congr 1
      rw [finsum_eq_sum_of_support_subset _ (s := R.support) ?_]
      · rfl
      · intro l hl
        by_contra h
        simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
        exact hl (by simp [h])
    have hle : ∑ᶠ l, φ l ≤ R.sum (fun l k => (k : ℝ) * logAbsNorm l) +
        χ * (logAbsDiscriminant2 F + finrank ℚ F * Real.log n) := by
      rw [hsum, hPlainN.2]
      have := hLData.2
      have : χ * (∑ᶠ l, P.ramificationIndex l) ≤ χ * logAbsDiscriminant2 F := mul_le_mul_of_nonneg_left this hχ
      nlinarith
    have hDApplied := D.finsum_fibre_eq_finrank_mul φ hPhiFinite
    have hFinrankPos2 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ E := by positivity
    have hinf : ∑ v : InfinitePlace E, (v.mult : ℝ) * y (T.inf v) = finrank ℚ E * a := by
      simp only [hyi]
      rw [← Finset.sum_mul]
      exact_mod_cast congrArg (fun k : ℕ => (k : ℝ) * a) InfinitePlace.sum_mult_eq
    have hfin : ∑ᶠ v, y (T.fin v) = finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F := by
      rw [eq_div_iff hFinrankPos2.ne', mul_comm, ← hDApplied]
      simp only [hyf]
    unfold Ext.total_layout_size_le
    rw [hinf, hfin]
    have key : finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F ≤
        finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * logAbsNorm l) + χ * logAbsDiscriminant2 F) / finrank ℚ F +
          χ * Real.log n) := by
      rw [div_le_iff₀ hFinrankPos2]
      have h2 := mul_le_mul_of_nonneg_left hle hFinrankNonneg
      have h3 : finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * logAbsNorm l) + χ * logAbsDiscriminant2 F) /
          finrank ℚ F + χ * Real.log n) * finrank ℚ F = finrank ℚ E *
          (R.sum (fun l k => (k : ℝ) * logAbsNorm l) + χ * (logAbsDiscriminant2 F + finrank ℚ F * Real.log n)) := by
        field_simp
        ring
      rw [h3]
      exact h2
    nlinarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
