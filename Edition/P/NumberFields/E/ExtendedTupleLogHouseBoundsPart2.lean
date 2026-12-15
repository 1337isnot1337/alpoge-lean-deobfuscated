/- Reading edition
Checks the original and added coordinates separately to establish weighted logarithmic
house bounds after doubling the height parameter.
-/

import P.NumberFields.E.ExtendedSystemBoundStatementsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory MvPolynomial NumberField HeightElimination

private lemma affine_bound_le_quarter_double {x t J L : ℝ} (hIndexJ : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem extended_point_height_bounds : ExtendedPointHeightBounds := by
  intro F _ _ ι s J z u τ U V hIndexJ hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change logHouse (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change logHouse (U j) ≤ 1 / 4 * (2 * J)
      exact affine_bound_le_quarter_double hIndexJ hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change logHouse (V j) ≤ 1 / 4 * (2 * J)
      exact affine_bound_le_quarter_double hIndexJ hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
