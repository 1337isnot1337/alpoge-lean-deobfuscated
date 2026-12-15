/- Reading edition
Proves that the identity symplectic matrix acts trivially on Siegel matrices by writing
its complex image as identity blocks and simplifying the fractional linear action.
-/

module
public import P.AbelianHeights.T.ThetaTransformationHypotheses

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

private lemma one_map_intCast_eq_fromBlocks (g : ℕ) :
    (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map (Int.cast : ℤ → ℂ) =
      fromBlocks 1 0 0 1 := by
  rw [Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.fromBlocks_one]

theorem identity_acts_trivially : identityActsTrivially := by
  intro g τ
  rw [siegelAction, siegelDenominator, one_map_intCast_eq_fromBlocks, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

end ArithmeticCore.AbelianHeights2
