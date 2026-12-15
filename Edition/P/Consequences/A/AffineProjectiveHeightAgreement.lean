/- Reading edition
Identifies the affine height of a projective coordinate ratio with the normalized
projective height when the second coordinate is nonzero.
-/

module
public import P.Consequences.P.ProjectiveDynamicsAndPrimitiveDivisors

@[expose] public section

namespace ArithmeticResults

open ProjectiveDynamics

theorem affine_height_eq_projective_height : AffineProjectiveHeightEquality := by
  intro F _ _ x _
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [StatementData.ht, normalizedProjectiveHeight, affineRatio, Height.logHeight₁_div_eq_logHeight, hx]

end ArithmeticResults
