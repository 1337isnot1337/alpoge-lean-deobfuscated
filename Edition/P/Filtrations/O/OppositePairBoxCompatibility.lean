/- Reading edition
For an opposite pair, records norm equality and cancellation properties, and shows box
sums of compatible opposite pairs remain opposite and preserve cancellation against
further elements.
-/

module

public import P.Auxiliary.F.FiltrationPairingAndOpposites

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.Filtration2.IsOpposite
open MetricCone
variable {L : Type*} [CompleteValuedLattice L] {n n' m m' x z : Filtration2 L} (h : IsOpposite n n')
include h

theorem norm_eq2 : norm2 n' = norm2 n := (norm_inner_dist_of_box_eq_zero h).1
theorem admissible_of_choice (hz : CancelsOnSteps n n' z) : Orthogonal2 n n' z := h.compatible_iff_params_ok.1 hz
theorem cancels_of_le_either (hz : 0 ≤ pairing2 z n + pairing2 z n') : CancelsOnSteps n n' z :=
  h.compatible_iff_params_ok.2 ((h.inner_add_inner_nonpos z).antisymm hz)
theorem inner_opposite_eq_neg (hz : CancelsOnSteps n n' z) : pairing2 z n' = -pairing2 z n :=
  eq_neg_of_add_eq_zero_right (h.admissible_of_choice hz)
theorem inner_box_smul_of_cancels (hx : CancelsOnSteps n n' x) (hz : CancelsOnSteps n n' z) (t : ℝ≥0) :
    pairing2 z (x ⊞₂ t • n) = pairing2 z x + t * pairing2 z n := by
  rw [(h.smul t).inner_box_left_of_compatible (h.compatible_smul_pair hx t) (h.compatible_smul_pair hz t), inner_smul_right2]
theorem box (hm : IsOpposite m m') (h₁ : CancelsOnSteps n n' m) (h₂ : CancelsOnSteps n n' m') : IsOpposite (m ⊞₂ n) (m' ⊞₂ n') :=
  (box_opposite_pairs_compatible h hm (h.admissible_of_choice h₁) (h.admissible_of_choice h₂)).1
theorem cancels_on_steps_box (hm : IsOpposite m m') (h₁ : CancelsOnSteps n n' m) (h₂ : CancelsOnSteps n n' m') (hz : CancelsOnSteps n n' z)
    (hz' : CancelsOnSteps m m' z) : CancelsOnSteps (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.box hm h₁ h₂).compatible_iff_params_ok.2 ((box_opposite_pairs_compatible h hm (h.admissible_of_choice h₁) (h.admissible_of_choice h₂)).2 z (h.admissible_of_choice hz)
    (hm.admissible_of_choice hz'))
end AuxiliaryTheory.Filtration2.IsOpposite
