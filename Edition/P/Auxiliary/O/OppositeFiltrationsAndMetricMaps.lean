/- Reading edition
On opposite pairs, proves CancelsOnSteps x x' z ↔ pairing2 z x + pairing2 z x' = 0 and
⊞₂ cancellation and isometry for compatible z. Shows map2 f is 1-Lipschitz for val-,
⊤-preserving monotone f (isometry if ⊓-preserving), as are interval restrictions.
-/

module

public import P.Auxiliary.F.FiltrationMomentsAndIndicators
public import P.Auxiliary.O.OppositePairsAndCompatibleTranslations
public import P.Auxiliary.C.CompleteValuedLatticeUltralimits
import P.Filtrations.I.IntervalFiltrationGramDifferences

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
    pairing2 (indicator2 S) x + pairing2 (indicator2 T) x ≤ pairing2 (indicator2 (S ⊔ T)) x + pairing2 (indicator2 (S ⊓ T)) x := FiltrationGeometry.inner_indicator_supermodular x S T
theorem inner_eq_indicator_extension (z x : Filtration2 L) : pairing2 z x = integratedDegree (fun S => pairing2 (indicator2 S) x) z := FiltrationGeometry.inner_eq_indicator_extension z x
theorem inner_indicator_top (x : Filtration2 L) : pairing2 (indicator2 ⊤) x = x.firstMoment := by rw [indicator_top, inner_const_left, one_mul]
theorem abs_inner_indicator_sub_le (S T : L) (x : Filtration2 L) :
    |pairing2 (indicator2 S) x - pairing2 (indicator2 T) x| ≤ norm2 x * √(ValuedLattice.dist2 S T) := FiltrationGeometry.abs_inner_indicator_sub_le S T x
theorem inner_indicator_mono (S : L) {x y : Filtration2 L} (h : x ≤ y) : pairing2 (indicator2 S) x ≤ pairing2 (indicator2 S) y := FiltrationGeometry.inner_indicator_mono S h
theorem firstMoment_mono2 {x y : Filtration2 L} (h : x ≤ y) : x.firstMoment ≤ y.firstMoment := by simpa [inner_indicator_top] using inner_indicator_mono ⊤ h
theorem eq_of_le_of_degree_ge {x y : Filtration2 L} (h : x ≤ y) (hm : y.firstMoment ≤ x.firstMoment) : x = y := FiltrationGeometry.eq_of_le_of_degree_ge h hm
theorem step_greatest_maximizer (x : Filtration2 L) (a : ℝ) (S : L) :
    pairing2 (indicator2 S) x - a * val S ≤ pairing2 (indicator2 (x.step a)) x - a * val (x.step a) ∧
    (pairing2 (indicator2 (x.step a)) x - a * val (x.step a) ≤ pairing2 (indicator2 S) x - a * val S → S ≤ x.step a) := FiltrationGeometry.step_greatest_maximizer x a S

theorem IsOpposite.symm {x x' : Filtration2 L} (h : IsOpposite x x') : IsOpposite x' x := (box_comm _ _).trans h
theorem IsOpposite.smul {x x' : Filtration2 L} (h : IsOpposite x x') (a : ℝ≥0) : IsOpposite (a • x) (a • x') := smul_box_eq_zero h a
theorem IsOpposite.marginalMeasure {x x' : Filtration2 L} (h : IsOpposite x x') : x'.marginalMeasure = x.marginalMeasure.map Neg.neg := FiltrationGeometry.law_eq_map_neg h
theorem IsOpposite.firstMoment {x x' : Filtration2 L} (h : IsOpposite x x') : x'.firstMoment = -x.firstMoment := FiltrationGeometry.firstMoment_eq_neg h
theorem IsOpposite.isCompl_step_of_no_atom {x x' : Filtration2 L} (h : IsOpposite x x') {a : ℝ} (ha : x.marginalMeasure {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := FiltrationGeometry.isCompl_step_of_no_atom2 h ha
theorem IsOpposite.isCompl_step_iSup_gt {x x' : Filtration2 L} (h : IsOpposite x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := FiltrationGeometry.isCompl_step_iSup_gt_neg h a
theorem opposite_of_dense_isCompl {x x' : Filtration2 L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : IsOpposite x x' := FiltrationGeometry.opposite_of_dense_isCompl hD h
theorem IsOpposite.comp {x x' : Filtration2 L} (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hφ' : MonotoneWithLinearGrowth fun a => -φ (-a)) :
    IsOpposite (comp φ hφ x) (comp _ hφ' x') := FiltrationGeometry.isOpposite_comp_reflected h φ hφ hφ'
theorem IsOpposite.inner_add_inner_nonpos {x x' : Filtration2 L} (h : IsOpposite x x') (z : Filtration2 L) : pairing2 z x + pairing2 z x' ≤ 0 := inner_add_nonpos_of_box_eq_zero h z
theorem IsOpposite.compatible_iff_inner_add_eq_zero {x x' : Filtration2 L} (h : IsOpposite x x') (z : Filtration2 L) : CancelsOnSteps x x' z ↔ pairing2 z x + pairing2 z x' = 0 :=
  FiltrationGeometry.compatible_iff_inner_add_eq_zero h z
theorem IsOpposite.cancelsOnSteps_iff_innerCancels {x x' : Filtration2 L} (h : IsOpposite x x') {z : Filtration2 L} : CancelsOnSteps x x' z ↔ PairingSumZero x x' z := h.compatible_iff_inner_add_eq_zero z
theorem IsOpposite.isCellSplit_iff {x x' : Filtration2 L} (h : IsOpposite x x') (S : L) : IsCellSplit x x' S ↔
    ∀ a, x.marginalMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := FiltrationGeometry.isCellSplit_iff h S
theorem IsCellSplit.symm {x x' : Filtration2 L} {S : L} (h : IsCellSplit x x' S) : IsCellSplit x' x S := (add_comm _ _).trans h
theorem CancelsOnSteps.symm {x x' z : Filtration2 L} (h : CancelsOnSteps x x' z) : CancelsOnSteps x' x z := fun a => (h a).symm
theorem IsOpposite.compatible_elements_closed {x x' : Filtration2 L} (h : IsOpposite x x') : IsCellSplit x x' ⊥ ∧ IsCellSplit x x' ⊤ ∧
    SupClosed {S | IsCellSplit x x' S} ∧ InfClosed {S | IsCellSplit x x' S} ∧
    ValuedLattice.valClosure {S | IsCellSplit x x' S} ⊆ {S | IsCellSplit x x' S} := FiltrationGeometry.compatible_elements_closed h
theorem IsOpposite.compatible_element_comp {x x' : Filtration2 L} (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hφ' : MonotoneWithLinearGrowth fun a => -φ (-a))
    {S : L} (hS : IsCellSplit x x' S) : IsCellSplit (Filtration2.comp φ hφ x) (Filtration2.comp _ hφ' x') S := FiltrationGeometry.compatible_element_comp h φ hφ hφ' hS
section Shift
variable {n n' x y z : Filtration2 L} (h : IsOpposite n n')
include h
theorem IsOpposite.compatible_left : CancelsOnSteps n n' n := h.cancelsOnSteps_iff_innerCancels.2 (compatible_self_of_box_eq_zero h)
theorem IsOpposite.compatible_right : CancelsOnSteps n n' n' := h.symm.compatible_left.symm
theorem IsOpposite.compatible_const (c : ℝ) : CancelsOnSteps n n' (const c) :=
  (h.compatible_iff_inner_add_eq_zero _).2 (by rw [inner_const_left, inner_const_left, h.firstMoment]; ring)
theorem IsOpposite.compatible_smul (hx : CancelsOnSteps n n' x) (a : ℝ≥0) : CancelsOnSteps n n' (a • x) :=
  h.cancelsOnSteps_iff_innerCancels.2 ((h.cancelsOnSteps_iff_innerCancels.1 hx).smul a)
theorem IsOpposite.compatible_box (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) : CancelsOnSteps n n' (x ⊞₂ y) :=
  h.cancelsOnSteps_iff_innerCancels.2 (PairingSumZero.box h (h.cancelsOnSteps_iff_innerCancels.1 hx) (h.cancelsOnSteps_iff_innerCancels.1 hy))
theorem IsOpposite.compatible_set_closed : CompleteCATZeroSpace.NonemptyClosedConvexSet {z | CancelsOnSteps n n' z} := by
  simpa only [h.cancelsOnSteps_iff_innerCancels] using isClosedCone_compatible h
theorem IsOpposite.compatible_smul_pair (hx : CancelsOnSteps n n' x) (a : ℝ≥0) : CancelsOnSteps (a • n) (a • n') x :=
  (h.smul a).cancelsOnSteps_iff_innerCancels.2 ((h.cancelsOnSteps_iff_innerCancels.1 hx).smul_left2 a)
theorem IsOpposite.box_opposite_cancel (hx : CancelsOnSteps n n' x) : x ⊞₂ n ⊞₂ n' = x := PairingSumZero.box_add_cancel_of_orthogonal h (h.cancelsOnSteps_iff_innerCancels.1 hx)
theorem IsOpposite.inner_box_of_compatible (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) : pairing2 n (x ⊞₂ y) = pairing2 n x + pairing2 n y :=
  PairingSumZero.inner_box_of_compatible h (h.cancelsOnSteps_iff_innerCancels.1 hx) (h.cancelsOnSteps_iff_innerCancels.1 hy)
theorem IsOpposite.inner_box_right_of_cancelsOnSteps (hx : CancelsOnSteps n n' x) (hz : CancelsOnSteps n n' z) : pairing2 z (x ⊞₂ n) = pairing2 z x + pairing2 z n :=
  PairingSumZero.inner_box_right_of_pairingSumZero h (h.cancelsOnSteps_iff_innerCancels.1 hx) (h.cancelsOnSteps_iff_innerCancels.1 hz)
theorem IsOpposite.dist_box_right_eq_of_cancellation (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  PairingSumZero.dist_box_right_eq_of_orthogonal h (h.cancelsOnSteps_iff_innerCancels.1 hx) (h.cancelsOnSteps_iff_innerCancels.1 hy)
theorem IsOpposite.box_assoc_of_compatible (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  PairingSumZero.box_assoc2 h (h.cancelsOnSteps_iff_innerCancels.1 hx) (h.cancelsOnSteps_iff_innerCancels.1 hy)
end Shift
theorem IsOpposite.box_right_cancel {x x' z z' : Filtration2 L} (h : IsOpposite x x') (hz : CancelsOnSteps x x' z) (hz' : CancelsOnSteps x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' := by rw [← h.box_opposite_cancel hz, e, h.box_opposite_cancel hz']

section MonotoneMap
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hValEq : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
theorem inner_le_map_and_norm_map (x y : Filtration2 L) :
    pairing2 x y ≤ pairing2 (map2 f hValEq ht x) (map2 f hValEq ht y) ∧ norm2 (map2 f hValEq ht x) = norm2 x := FiltrationGeometry.inner_le_map_and_norm_map f hValEq ht x y
theorem map_smul2 (t : ℝ≥0) (x : Filtration2 L) : map2 f hValEq ht (t • x) = t • map2 f hValEq ht x := map_scale f hValEq ht t x
theorem map_zero3 : map2 f hValEq ht 0 = 0 := map_const2 f hValEq ht 0
theorem lipschitz_map : LipschitzWith 1 (map2 f hValEq ht) := by
  refine LipschitzWith.mk_one fun x y => (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  have := (inner_le_map_and_norm_map f hValEq ht x y).1
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, (inner_le_map_and_norm_map f hValEq ht x y).2, (inner_le_map_and_norm_map f hValEq ht y x).2]
  linarith
theorem dist_map_eq_of_inner_eq {x y : Filtration2 L} (h : pairing2 (map2 f hValEq ht x) (map2 f hValEq ht y) = pairing2 x y) :
    dist (map2 f hValEq ht x) (map2 f hValEq ht y) = dist x y := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, (inner_le_map_and_norm_map f hValEq ht x y).2, (inner_le_map_and_norm_map f hValEq ht y x).2, h]
theorem map_box_of_dist_eq2 {x y : Filtration2 L} (h : dist (map2 f hValEq ht x) (map2 f hValEq ht y) = dist x y) :
    map2 f hValEq ht (x ⊞₂ y) = map2 f hValEq ht x ⊞₂ map2 f hValEq ht y :=
  map_box_of_dist_eq (lipschitz_map f hValEq ht) (map_smul2 f hValEq ht) h
theorem map_box_of_inner_eq (x y : Filtration2 L) (h : pairing2 (map2 f hValEq ht x) (map2 f hValEq ht y) = pairing2 x y) :
    map2 f hValEq ht (x ⊞₂ y) = map2 f hValEq ht x ⊞₂ map2 f hValEq ht y :=
  map_box_of_dist_eq2 f hValEq ht (dist_map_eq_of_inner_eq f hValEq ht h)
theorem joint_measure_map_of_inner_le {x y : Filtration2 L} (h : pairing2 (map2 f hValEq ht x) (map2 f hValEq ht y) ≤ pairing2 x y) :
    jointMeasure (map2 f hValEq ht x) (map2 f hValEq ht y) = jointMeasure x y := FiltrationGeometry.joint_measure_map_of_inner_le f hValEq ht h
theorem IsOpposite.map2 {x x' : Filtration2 L} (h : IsOpposite x x') (e : dist (map2 f hValEq ht x) (map2 f hValEq ht x') = dist x x') :
    IsOpposite (map2 f hValEq ht x) (map2 f hValEq ht x') := by
  rw [IsOpposite, ← map_box_of_dist_eq2 f hValEq ht e, h, map_zero3]
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
theorem isometry_map : Isometry (map2 f hValEq ht) := .of_dist_eq (dist_map_of_preserves_inf f hValEq ht hi)
theorem joint_measure_map (x y : Filtration2 L) : jointMeasure (map2 f hValEq ht x) (map2 f hValEq ht y) = jointMeasure x y :=
  jointMeasure_unique _ _ fun a b => by rw [jointMeasure_Ici_prod_Ici, step_map, step_map, ← hi, hValEq]
theorem inner_map (x y : Filtration2 L) : pairing2 (map2 f hValEq ht x) (map2 f hValEq ht y) = pairing2 x y :=
  inner_isometry_of_map_zero (isometry_map f hValEq ht hi) (map_zero3 f hValEq ht) x y
theorem map_box (x y : Filtration2 L) : map2 f hValEq ht (x ⊞₂ y) = map2 f hValEq ht x ⊞₂ map2 f hValEq ht y :=
  map_box_of_dist_eq2 f hValEq ht (dist_map_of_preserves_inf f hValEq ht hi x y)
theorem range_map_eq : Set.range (map2 f hValEq ht) = {y | ∀ a, y.step a ∈ Set.range f} := FiltrationGeometry.range_map_eq f hValEq ht hi
end MonotoneMap
theorem dist_map_bounded_le {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ) (hValBound ht hb) (x y : Filtration2 L) :
    dist (mapBounded f C hValBound ht hb x) (mapBounded f C hValBound ht hb y) ≤ √C * dist x y := FiltrationGeometry.dist_map_bounded_le f C hValBound ht hb x y

instance (S : L) : Fact (⊥ ≤ S) := ⟨bot_le⟩
instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem lipschitz_restrict (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (restrictInterval b a) :=
  .mk_one fun x y => (dist_map_bounded_le (intervalProjection b a) 1 _ _ _ x y).trans_eq (by simp)
theorem degree_restrict (b a : L) [Fact (b ≤ a)] (x : Filtration2 L) : (restrictInterval b a x).firstMoment = pairing2 (indicator2 a) x - pairing2 (indicator2 b) x := FiltrationGeometry.degree_restrict x
theorem integral_pos_part_le_box {x y : Filtration2 L} (h : ∀ a, 0 ≤ pairing2 (indicator2 (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.marginalMeasure ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).marginalMeasure := FiltrationGeometry.integral_pos_part_le_box h c
end Filtration2

end AuxiliaryTheory
