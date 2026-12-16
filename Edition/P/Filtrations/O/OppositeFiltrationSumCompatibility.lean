/- Reading edition
Proves norm2 n' = norm2 n for IsOpposite n n', derives pairing laws under
CancelsOnSteps, and shows compatible ⊞₂ sums preserve IsOpposite and CancelsOnSteps.
-/

module

public import P.Auxiliary.O.OppositeFiltrationsAndMetricMaps

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.Filtration2.IsOpposite
open MetricCone
variable {L : Type*} [CompleteValuedLattice L] {n n' m m' x z : Filtration2 L} (h : IsOpposite n n')
include h

theorem norm_eq2 : norm2 n' = norm2 n := (norm_inner_dist_of_box_eq_zero h).1
theorem pairingSumZero_of_cancelsOnSteps (hz : CancelsOnSteps n n' z) : PairingSumZero n n' z := h.cancelsOnSteps_iff_innerCancels.1 hz
theorem cancelsOnSteps_of_nonneg_pairing_add (hz : 0 ≤ pairing2 z n + pairing2 z n') : CancelsOnSteps n n' z := (h.compatible_iff_inner_add_eq_zero z).2 (le_antisymm (h.inner_add_inner_nonpos z) hz)
theorem inner_opposite_eq_neg (hz : CancelsOnSteps n n' z) : pairing2 z n' = -pairing2 z n := eq_neg_of_add_eq_zero_right (h.pairingSumZero_of_cancelsOnSteps hz)
theorem inner_box_smul_of_cancels (hx : CancelsOnSteps n n' x) (hz : CancelsOnSteps n n' z) (t : ℝ≥0) :
    pairing2 z (x ⊞₂ t • n) = pairing2 z x + t * pairing2 z n := by
  rw [(h.smul t).inner_box_right_of_cancelsOnSteps (h.compatible_smul_pair hx t) (h.compatible_smul_pair hz t), inner_smul_right2]
theorem box (hm : IsOpposite m m') (h₁ : CancelsOnSteps n n' m) (h₂ : CancelsOnSteps n n' m') : IsOpposite (m ⊞₂ n) (m' ⊞₂ n') :=
  (box_opposite_pairs_compatible h hm (h.pairingSumZero_of_cancelsOnSteps h₁) (h.pairingSumZero_of_cancelsOnSteps h₂)).1
theorem cancels_on_steps_box (hm : IsOpposite m m') (h₁ : CancelsOnSteps n n' m) (h₂ : CancelsOnSteps n n' m') (hz : CancelsOnSteps n n' z)
    (hz' : CancelsOnSteps m m' z) : CancelsOnSteps (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.box hm h₁ h₂).cancelsOnSteps_iff_innerCancels.2 ((box_opposite_pairs_compatible h hm (h.pairingSumZero_of_cancelsOnSteps h₁) (h.pairingSumZero_of_cancelsOnSteps h₂)).2 z (h.pairingSumZero_of_cancelsOnSteps hz) (hm.pairingSumZero_of_cancelsOnSteps hz'))

end AuxiliaryTheory.Filtration2.IsOpposite
