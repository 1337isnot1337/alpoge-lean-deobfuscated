/- Reading edition
Uses a logarithmic discriminant estimate involving a factorial to establish a number field
bound for an iterated growth lift.
-/

module
public import P.Consequences.D.DiscriminantBoundForAdjoinedElements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module

theorem lift_discriminant_bound : AdjoinDiscriminantStatement := by
  intro G G' hGG g F E _ _ _ _ V hV
  obtain ⟨inst, hm, c, hc, hDiscProp⟩ := AdjoinDiscriminantStatement.exists_adjoin_finrank_discr_bound (F := F) V hV
  obtain ⟨hg, hTSpec, hT⟩ := AdjoinDiscriminantStatement.adjoin_discr_bounds_le_lift hGG (n := finrank ℚ F) hm hc
  refine ⟨inst, hm.trans hg, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ F] at hDiscProp
  have hDF : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  calc _ ≤ _ := hDiscProp
    _ ≤ G' (g + finrank ℚ F) + G' (g + finrank ℚ F) * Real.log |(discr F : ℝ)| :=
        add_le_add (by exact_mod_cast hT) (mul_le_mul_of_nonneg_right (by exact_mod_cast hTSpec) hDF)
    _ = _ := by ring

end ArithmeticResults.LogCotangent2
