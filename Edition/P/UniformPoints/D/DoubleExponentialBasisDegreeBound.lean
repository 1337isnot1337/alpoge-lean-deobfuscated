/- Reading edition
Combines the basis degree induction step with removal of the companion hypothesis and
exponent monotonicity to obtain a uniform double exponential basis degree bound.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.D.DoubleExponentialInductionBounds
set_option autoImplicit false
namespace UniformPoints2.BasisDegreeRecurrence.C
theorem mono {v : Prop} {n B B' : ℕ} (h : UniformPoints2.C.UniformBasisDegreeBound v n B) (l : B ≤ B') : UniformPoints2.C.UniformBasisDegreeBound v n B' := by
  repeat intro _
  refine Exists.imp (fun m a => ⟨a.1.trans l, a.2⟩) (?_ : ∃ m ≤ B, _)
  apply h <;> assumption
theorem all (joint_bound_of_volume_and_translation : UniformPoints2.C.BasisDegreeInductionStep) (graded_bound_of_base_extension : UniformPoints2.C.RemoveCompanionHypothesis) : UniformPoints2.C.DoubleExponentialBasisBound := fun n => mono (pow_ex_of_product_recurrence (fun n b m z h => graded_bound_of_base_extension _ _ (joint_bound_of_volume_and_translation n b m z h)) n) (pow_ex_le_double_exponential n)
end UniformPoints2.BasisDegreeRecurrence.C
