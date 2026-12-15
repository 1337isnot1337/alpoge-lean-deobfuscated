/- Reading edition
Uses positivity of the number field degree and assumed height identities to derive scalar
height estimates for multiplication and addition.
-/

module
public import P.Roth.N.NormalizedHeightAndRadicalReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

private lemma field_degree_cast_pos (K : Type) [Field K] [NumberField K] :
    (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos

theorem scalar_height_bounds_of_identities : MulAddBoundsFromNormalization := by
  intro hB K _ _ a b
  have hd := field_degree_cast_pos K
  rw [hB.1 K (a * b), hB.1 K (a + b), hB.1 K a, hB.1 K b]
  constructor
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) hd.le
  · have h := Height.logHeight₁_add_le a b
    rw [totalWeight_eq_finrank K] at h
    calc Height.logHeight₁ (a + b) / (Module.finrank ℚ K : ℝ)
        ≤ ((Module.finrank ℚ K : ℝ) * Real.log 2 + Height.logHeight₁ a + Height.logHeight₁ b) /
            (Module.finrank ℚ K : ℝ) := div_le_div_of_nonneg_right h hd.le
      _ = _ := by field_simp; ring

end ArithmeticCore.Roth2.Subspace2
