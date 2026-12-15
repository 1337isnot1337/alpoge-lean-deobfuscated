/- Reading edition
Derives the length to selection reduction for tower constants from scale bounds with all
index cardinalities and stage parameters bounded by a.
-/

import P.Arithmetic.U.UniformTupleRuleBoundAmplification
import P.Arithmetic.A.AmplificationFactorSizeInstance
import P.Arithmetic.T.TowerBoundReductionStatements

namespace ArithmeticCore.ConstantTuple2.Sized2

theorem length_to_selection_of_large_point_bound (h : AmplifiedScaleBounds) : TowerConstants2.lengthToSelectionReduction := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := amplificationSize a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine coordinate_vanishing_of_rule_system_prime (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (AuxiliaryBounds ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end ArithmeticCore.ConstantTuple2.Sized2
