/- Reading edition
Shows the twisted theta ideal with identity relabeling and unit scalars coincides with the
ordinary theta ideal, by unfolding definitions and simplifying.
-/

module
public import P.AbelianHeights.G.GaloisConjugationOfThetaConstants

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem twisted_ideal_trivial_eq : TrivialTwistRelationIdeal := by
  intro g M L _ i τ
  simp only [thetaRelationIdeal2, thetaRelationIdeal, Equiv.refl_apply, one_mul]

end ArithmeticCore.AbelianHeights2
