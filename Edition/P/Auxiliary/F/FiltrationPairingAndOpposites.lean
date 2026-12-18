/- Reading edition
Develops the pairing of real-indexed filtrations on a valued lattice with indicator
filtrations, proving supermodularity, monotonicity, a maximizer characterization of steps,
properties of opposite filtrations and their compatible elements, and behaviour under
value-preserving monotone maps.
-/

module

public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics
public import P.Auxiliary.U.UltralimitsOfValuedLattices
import P.Filtrations.I.IntervalProjectionUpperCompanion

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]
open MetricCone
theorem inner_indicator_supermodular (x : Filtration2 L) (S T : L) :
    pairing2 (indicator2 S) x + pairing2 (indicator2 T) x ≤ pairing2 (indicator2 (S ⊔ T)) x + pairing2 (indicator2 (S ⊓ T)) x :=
  FiltrationGeometry.inner_indicator_supermodular x S T
theorem inner_eq_indicator_extension (z x : Filtration2 L) : pairing2 z x = integratedDegree (fun S => pairing2 (indicator2 S) x) z :=
  FiltrationGeometry.inner_eq_indicator_extension z x
theorem inner_indicator_top (x : Filtration2 L) : pairing2 (indicator2 ⊤) x = x.mean2 := FiltrationGeometry.inner_indicator_top x
theorem abs_inner_indicator_sub_le (S T : L) (x : Filtration2 L) :
    |pairing2 (indicator2 S) x - pairing2 (indicator2 T) x| ≤ norm2 x * √(ValuedLattice.dist2 S T) :=
  FiltrationGeometry.abs_inner_indicator_sub_le S T x
theorem inner_indicator_mono (S : L) {x y : Filtration2 L} (h : x ≤ y) : pairing2 (indicator2 S) x ≤ pairing2 (indicator2 S) y :=
  FiltrationGeometry.inner_indicator_mono S h
theorem firstMoment_mono2 {x y : Filtration2 L} (h : x ≤ y) : x.mean2 ≤ y.mean2 := by
  rw [← inner_indicator_top, ← inner_indicator_top]
  exact inner_indicator_mono ⊤ h
theorem eq_of_le_of_degree_ge {x y : Filtration2 L} (h : x ≤ y) (hm : y.mean2 ≤ x.mean2) : x = y :=
  FiltrationGeometry.eq_of_le_of_degree_ge h hm
theorem step_greatest_maximizer (x : Filtration2 L) (a : ℝ) (S : L) :
    pairing2 (indicator2 S) x - a * val S ≤ pairing2 (indicator2 (x.step a)) x - a * val (x.step a) ∧
    (pairing2 (indicator2 (x.step a)) x - a * val (x.step a) ≤ pairing2 (indicator2 S) x - a * val S → S ≤ x.step a) :=
  FiltrationGeometry.step_greatest_maximizer x a S

theorem IsOpposite.symm {x x' : Filtration2 L} (h : IsOpposite x x') : IsOpposite x' x :=
  show x' ⊞₂ x = 0 from (box_comm x' x).trans h
theorem IsOpposite.smul {x x' : Filtration2 L} (h : IsOpposite x x') (a : ℝ≥0) : IsOpposite (a • x) (a • x') :=
  show a • x ⊞₂ a • x' = 0 from smul_box_eq_zero h a
theorem IsOpposite.extendedGroupLaw {x x' : Filtration2 L} (h : IsOpposite x x') : x'.extendedGroupLaw = x.extendedGroupLaw.map Neg.neg :=
  FiltrationGeometry.law_eq_map_neg h
theorem IsOpposite.mean2 {x x' : Filtration2 L} (h : IsOpposite x x') : x'.mean2 = -x.mean2 := FiltrationGeometry.firstMoment_eq_neg h
theorem IsOpposite.isCompl_step_of_no_atom {x x' : Filtration2 L} (h : IsOpposite x x') {a : ℝ} (ha : x.extendedGroupLaw {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := FiltrationGeometry.isCompl_step_of_no_atom2 h ha
theorem IsOpposite.isCompl_step_iSup_gt {x x' : Filtration2 L} (h : IsOpposite x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := FiltrationGeometry.isCompl_step_iSup_gt_neg h a
theorem opposite_of_dense_isCompl {x x' : Filtration2 L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : IsOpposite x x' := FiltrationGeometry.opposite_of_dense_isCompl hD h
theorem IsOpposite.comp {x x' : Filtration2 L} (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ)
    (hφ' : MonotoneWithLinearGrowth fun a => -φ (-a)) :
    IsOpposite (comp φ hφ x) (comp _ hφ' x') := FiltrationGeometry.isOpposite_comp_reflected h φ hφ hφ'
theorem IsOpposite.inner_add_inner_nonpos {x x' : Filtration2 L} (h : IsOpposite x x') (z : Filtration2 L) : pairing2 z x + pairing2 z x' ≤ 0 :=
  inner_add_nonpos_of_box_eq_zero h z
theorem IsOpposite.compatible_iff_inner_add_eq_zero {x x' : Filtration2 L} (h : IsOpposite x x') (z : Filtration2 L) :
    CancelsOnSteps x x' z ↔ pairing2 z x + pairing2 z x' = 0 :=
  FiltrationGeometry.compatible_iff_inner_add_eq_zero h z
theorem IsOpposite.compatible_iff_params_ok {x x' : Filtration2 L} (h : IsOpposite x x') {z : Filtration2 L} : CancelsOnSteps x x' z ↔ Orthogonal2 x x' z :=
  h.compatible_iff_inner_add_eq_zero z
theorem IsOpposite.isCellSplit_iff {x x' : Filtration2 L} (h : IsOpposite x x') (S : L) : IsCellSplit x x' S ↔
    ∀ a, x.extendedGroupLaw {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := FiltrationGeometry.isCellSplit_iff h S
theorem IsCellSplit.symm {x x' : Filtration2 L} {S : L} (h : IsCellSplit x x' S) : IsCellSplit x' x S :=
  show pairing2 (indicator2 S) x' + pairing2 (indicator2 S) x = 0 from (add_comm _ _).trans h
theorem CancelsOnSteps.symm {x x' z : Filtration2 L} (h : CancelsOnSteps x x' z) : CancelsOnSteps x' x z := fun a => (h a).symm
theorem IsOpposite.compatible_elements_closed {x x' : Filtration2 L} (h : IsOpposite x x') : IsCellSplit x x' ⊥ ∧ IsCellSplit x x' ⊤ ∧
    SupClosed {S | IsCellSplit x x' S} ∧ InfClosed {S | IsCellSplit x x' S} ∧
    ValuedLattice.valClosure {S | IsCellSplit x x' S} ⊆ {S | IsCellSplit x x' S} := FiltrationGeometry.compatible_elements_closed h
theorem IsOpposite.compatible_element_comp {x x' : Filtration2 L} (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ)
    (hφ' : MonotoneWithLinearGrowth fun a => -φ (-a)) {S : L} (hS : IsCellSplit x x' S) :
    IsCellSplit (Filtration2.comp φ hφ x) (Filtration2.comp _ hφ' x') S :=
  FiltrationGeometry.compatible_element_comp h φ hφ hφ' hS
section Shift
variable {n n' x y z : Filtration2 L} (h : IsOpposite n n')
include h
theorem IsOpposite.compatible_left : CancelsOnSteps n n' n := h.compatible_iff_params_ok.2 (compatible_self_of_box_eq_zero h)
theorem IsOpposite.compatible_right : CancelsOnSteps n n' n' := h.compatible_iff_params_ok.2 (compatible_self_of_box_eq_zero h.symm).symm
theorem IsOpposite.compatible_const (c : ℝ) : CancelsOnSteps n n' (const c) := by
  refine (h.compatible_iff_inner_add_eq_zero _).2 ?_
  rw [inner_const_left, inner_const_left, h.mean2]
  ring
theorem IsOpposite.compatible_smul (hx : CancelsOnSteps n n' x) (a : ℝ≥0) : CancelsOnSteps n n' (a • x) :=
  h.compatible_iff_params_ok.2 ((h.compatible_iff_params_ok.1 hx).smul a)
theorem IsOpposite.compatible_box (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) : CancelsOnSteps n n' (x ⊞₂ y) :=
  h.compatible_iff_params_ok.2 ((h.compatible_iff_params_ok.1 hx).box h (h.compatible_iff_params_ok.1 hy))
theorem IsOpposite.compatible_set_closed : CompleteCATZeroSpace.ClosedConvexSet {z | CancelsOnSteps n n' z} := by
  rw [show {z | CancelsOnSteps n n' z} = {z | Orthogonal2 n n' z} from Set.ext fun _ => h.compatible_iff_params_ok]
  exact isClosedCone_compatible h
theorem IsOpposite.compatible_smul_pair (hx : CancelsOnSteps n n' x) (a : ℝ≥0) : CancelsOnSteps (a • n) (a • n') x :=
  (h.smul a).compatible_iff_params_ok.2 ((h.compatible_iff_params_ok.1 hx).smul_left2 a)
theorem IsOpposite.box_opposite_cancel (hx : CancelsOnSteps n n' x) : x ⊞₂ n ⊞₂ n' = x :=
  (h.compatible_iff_params_ok.1 hx).field_point_ext_of_base_change h
theorem IsOpposite.inner_box_of_compatible (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) : pairing2 n (x ⊞₂ y) = pairing2 n x + pairing2 n y :=
  (h.compatible_iff_params_ok.1 hx).inner_box_of_compatible h (h.compatible_iff_params_ok.1 hy)
theorem IsOpposite.inner_box_left_of_compatible (hx : CancelsOnSteps n n' x) (hz : CancelsOnSteps n n' z) : pairing2 z (x ⊞₂ n) = pairing2 z x + pairing2 z n :=
  (h.compatible_iff_params_ok.1 hx).inner_box_left_of_compatible h (h.compatible_iff_params_ok.1 hz)
theorem IsOpposite.dist_box_eq_of_compatible (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  (h.compatible_iff_params_ok.1 hx).dist_box_eq_of_compatible h (h.compatible_iff_params_ok.1 hy)
theorem IsOpposite.box_add_assoc (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  (h.compatible_iff_params_ok.1 hx).box_assoc2 h (h.compatible_iff_params_ok.1 hy)
end Shift
theorem IsOpposite.field_point_ext_of_base_change {x x' z z' : Filtration2 L} (h : IsOpposite x x') (hz : CancelsOnSteps x x' z) (hz' : CancelsOnSteps x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' :=
  calc z = z ⊞₂ x ⊞₂ x' := (h.box_opposite_cancel hz).symm
    _ = z' ⊞₂ x ⊞₂ x' := by rw [e]
    _ = z' := h.box_opposite_cancel hz'

section ValuationPreservingMaps
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
theorem inner_le_map_and_norm_map (x y : Filtration2 L) :
    pairing2 x y ≤ pairing2 (map2 f hWitness ht x) (map2 f hWitness ht y) ∧ norm2 (map2 f hWitness ht x) = norm2 x :=
  FiltrationGeometry.inner_le_map_and_norm_map f hWitness ht x y
theorem map_smul2 (t : ℝ≥0) (x : Filtration2 L) : map2 f hWitness ht (t • x) = t • map2 f hWitness ht x := by
  rw [smul_eq_actOn, smul_eq_actOn, map_scale]
theorem map_zero3 : map2 f hWitness ht 0 = 0 := by
  simp only [zero_eq_mk2, map_const2]
theorem lipschitz_map : LipschitzWith 1 (map2 f hWitness ht) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  obtain ⟨hxy, hx⟩ := inner_le_map_and_norm_map f hWitness ht x y
  have hy := (inner_le_map_and_norm_map f hWitness ht y x).2
  rw [NNReal.coe_one, one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, hx, hy]
  linarith
theorem dist_map_eq_of_inner_eq {x y : Filtration2 L} (h : pairing2 (map2 f hWitness ht x) (map2 f hWitness ht y) = pairing2 x y) :
    dist (map2 f hWitness ht x) (map2 f hWitness ht y) = dist x y := by
  have hx := (inner_le_map_and_norm_map f hWitness ht x y).2
  have hy := (inner_le_map_and_norm_map f hWitness ht y x).2
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, hx, hy, h]
theorem map_box_of_dist_eq2 {x y : Filtration2 L}
    (h : dist (map2 f hWitness ht x) (map2 f hWitness ht y) = dist x y) :
    map2 f hWitness ht (x ⊞₂ y) = map2 f hWitness ht x ⊞₂ map2 f hWitness ht y :=
  map_box_of_dist_eq (lipschitz_map f hWitness ht) (map_smul2 f hWitness ht) h
theorem map_box_of_inner_eq (x y : Filtration2 L) (h : pairing2 (map2 f hWitness ht x) (map2 f hWitness ht y) = pairing2 x y) :
    map2 f hWitness ht (x ⊞₂ y) = map2 f hWitness ht x ⊞₂ map2 f hWitness ht y :=
  map_box_of_dist_eq2 f hWitness ht (dist_map_eq_of_inner_eq f hWitness ht h)
theorem joint_measure_map_of_inner_le {x y : Filtration2 L} (h : pairing2 (map2 f hWitness ht x) (map2 f hWitness ht y) ≤ pairing2 x y) :
    jointMeasure (map2 f hWitness ht x) (map2 f hWitness ht y) = jointMeasure x y :=
  FiltrationGeometry.joint_measure_map_of_inner_le f hWitness ht h
theorem IsOpposite.map2 {x x' : Filtration2 L} (h : IsOpposite x x')
    (e : dist (map2 f hWitness ht x) (map2 f hWitness ht x') = dist x x') :
    IsOpposite (map2 f hWitness ht x) (map2 f hWitness ht x') := by
  show Filtration2.map2 f hWitness ht x ⊞₂ Filtration2.map2 f hWitness ht x' = 0
  rw [← map_box_of_dist_eq2 f hWitness ht e, show x ⊞₂ x' = 0 from h, map_zero3]
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
theorem isometry_map : Isometry (map2 f hWitness ht) :=
  Isometry.of_dist_eq fun x y => dist_map_of_preserves_inf f hWitness ht hi x y
theorem inner_map (x y : Filtration2 L) : pairing2 (map2 f hWitness ht x) (map2 f hWitness ht y) = pairing2 x y :=
  inner_isometry_of_map_zero (isometry_map f hWitness ht hi) (map_zero3 f hWitness ht) x y
theorem joint_measure_map (x y : Filtration2 L) : jointMeasure (map2 f hWitness ht x) (map2 f hWitness ht y) = jointMeasure x y :=
  joint_measure_map_of_inner_le f hWitness ht (inner_map f hWitness ht hi x y).le
theorem map_box (x y : Filtration2 L) :
    map2 f hWitness ht (x ⊞₂ y) = map2 f hWitness ht x ⊞₂ map2 f hWitness ht y :=
  map_box_of_dist_eq2 f hWitness ht (dist_map_of_preserves_inf f hWitness ht hi x y)
theorem range_map_eq : Set.range (map2 f hWitness ht) = {y | ∀ a, y.step a ∈ Set.range f} :=
  FiltrationGeometry.range_map_eq f hWitness ht hi
end ValuationPreservingMaps
theorem dist_map_bounded_le {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ) (hWitness ht hb) (x y : Filtration2 L) :
    dist (mapBounded f C hWitness ht hb x) (mapBounded f C hWitness ht hb y) ≤ √C * dist x y :=
  FiltrationGeometry.dist_map_bounded_le f C hWitness ht hb x y

instance (S : L) : Fact (⊥ ≤ S) := ⟨bot_le⟩
instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem lipschitz_restrict (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (upper_companion b a) :=
  LipschitzWith.of_dist_le_mul fun x y =>
    (dist_map_bounded_le (intervalProjection b a) 1 (interval_projection_val_sub_le b a) _ _ x y).trans (by simp)
theorem degree_restrict (b a : L) [Fact (b ≤ a)] (x : Filtration2 L) :
    (upper_companion b a x).mean2 = pairing2 (indicator2 a) x - pairing2 (indicator2 b) x :=
  FiltrationGeometry.degree_restrict x
theorem integral_pos_part_le_box {x y : Filtration2 L} (h : ∀ a, 0 ≤ pairing2 (indicator2 (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.extendedGroupLaw ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).extendedGroupLaw :=
  FiltrationGeometry.integral_pos_part_le_box h c
end Filtration2

end AuxiliaryTheory
