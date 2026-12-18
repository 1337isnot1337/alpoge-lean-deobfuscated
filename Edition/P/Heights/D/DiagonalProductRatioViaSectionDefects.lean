/- Reading edition
Bounds the logarithmic ratio of diagonal product estimates by two matrix section defects
and an explicit correction depending on dimension and absolute value.
Warning: `reductionDefect` proves that logarithmic ratio bound. It constructs no
reduction and no defect object.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.M.MinorBoundsForDiagonalIntertwiners
set_option autoImplicit false

namespace CanonicalHeights2.P
theorem reductionDefect : CanonicalHeights2.DiagonalProductLogRatioBound := by
  intro v r r' A A' S T l l' α α' d d' t ht h h' α0 b
  have n : ∀ (B : Matrix (Fin r) (Fin r) Q) i j, v (B i j) ≤ localSupNorm v (B i) := fun B i j => le_ciSup (f := fun j => v (B i j)) (Finite.bddAbove_range _) j
  by_cases u : IsNonarchimedean v
  · exact DiagonalIntertwinerBounds.log_sub_log_le_det_defects v (w := fun _ => 1) (fun _ => zero_le_one) (DiagonalIntertwinerBounds.hAtom v u) (fun _ => by rw [wt, if_pos u, one_pow, mul_one]) (n A) (n A') d d' t ht h h' α0 b
  · exact DiagonalIntertwinerBounds.log_sub_log_le_det_defects v (w := fun m => m) (fun _ => Nat.cast_nonneg _) (DiagonalIntertwinerBounds.valuation_sum_le_card_mul v) (fun q => by
      rw [wt, if_neg u]
      exact_mod_cast DiagonalIntertwinerBounds.factorial_mul_pow_le_pow_two_mul q) (n A) (n A') d d' t ht h h' α0 b
end CanonicalHeights2.P
