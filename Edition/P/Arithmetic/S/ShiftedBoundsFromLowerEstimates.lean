/- Reading edition
Uses a lower estimate for one member of a pair to obtain a uniform shift for comparisons
at every natural number.
-/

import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal Classical

theorem exists_uniform_shift_of_lower_bound : CutEstimateStep := by
  intro F M _ _ _ r I h A B hA hB
  obtain ⟨c, hc⟩ := h.low A hA
  refine ⟨c, fun n => ?_⟩
  have h0 : ∀ j : ℕ, (n + c) • logSize id A - j • logSize id B ≤ (n + c) • logSize id A := fun j =>
    sub_le_self _ (nsmul_nonneg (logSize_nonneg id B) j)
  have h1 : ∀ j d : ℕ, HasDimAtMost F (boundedSections F ((n + c) • logSize id A - j • logSize id B)) d →
      HasDimAtMost F (boundedSections F ((n + c) • logSize id A)) (d + j * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro d hd
      rw [succ_nsmul, ← sub_sub] at hd
      exact (ih _ (h.cut A B hA hB (n + c) _ d (h0 j) hd)).mono subset_rfl (le_of_eq (by ring))
  obtain ⟨d, h2, h3⟩ := ((h.upper A hA (n + c)).mono (boundedSections.mono (h0 (n + c))) le_rfl).exists_exact_dimension
  exact ⟨d, by rwa [smul_sub], h1 _ d h3 _ (hc n)⟩

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
