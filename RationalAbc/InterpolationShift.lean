import RationalAbc.Lifts.OppositePoints
import RationalAbc.ProjectiveInterpolation

/-!
# Translating the data at the interpolation nodes

For opposite points n and n′, test the output against both. If the
pairings of each input cancel, both lower bounds are equalities. A
shift by a multiple of n therefore moves the output by exactly the
predicted amount along that direction.

To rule out extra motion, test the shifted section against the original,
then reverse the test using n′. The two inequalities bound the squared
distance to the predicted point by zero. This proof of the shift law
uses the support and probe inequalities directly. The archive instead
passes from integral filtration data to a limit.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K X Y : Type} [MetricSpace X] [MetricCone X] [HadamardSpace X]
  [MetricSpace Y] [MetricCone Y] (J : ProjectiveInterpolation K X Y)
  (N : Finset (OnePoint K)) (z : OnePoint K → X) (s : OnePoint K) {n n' : X}

-- Project 11 · P.M08575 · lines 25–35, 85–91
/-- Equality in the constant test for either sign of an opposite pair. -/
theorem inner_eq_of_opposite (hn : n ⊞₂ n' = 0)
    (hz : ∀ v ∈ N, IsConeOrthogonal n n' (z v)) :
    coneInner (J.interpolate N z s) n = ∑ v ∈ N, coneInner (z v) n := by
  have cancel : ∑ v ∈ N, coneInner (z v) n + ∑ v ∈ N, coneInner (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v hv => hz v hv
  refine le_antisymm ?_ (J.inner_le N z s n)
  linarith only [cancel, J.inner_le N z s n', opposite_sum_le hn (J.interpolate N z s)]

-- Project 11 · P.M23016 · lines 31–34
theorem interpolate_orthogonal (hn : n ⊞₂ n' = 0)
    (hz : ∀ v ∈ N, IsConeOrthogonal n n' (z v)) :
    IsConeOrthogonal n n' (J.interpolate N z s) := by
  rw [IsConeOrthogonal, J.inner_eq_of_opposite N z s hn hz,
    J.inner_eq_of_opposite N z s ((box_comm n' n).trans hn) (fun v hv => (hz v hv).symm),
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun v hv => hz v hv

-- Project 11 · P.M77331 · lines 27–29
-- Project 11 · P.M81457 · lines 32–33
-- The probe of a box sum dominates the old probe plus a constant test.
/-- Evaluate the support inequality at the unshifted optimizer. -/
private theorem shift_lower (hn : n ⊞₂ n' = 0) (hz : ∀ v ∈ N, IsConeOrthogonal n n' (z v))
    (a : OnePoint K → ℝ≥0) :
    coneNorm (J.interpolate N z s) ^ 2 + (↑(∑ v ∈ N, a v) : ℝ) * coneInner (J.interpolate N z s) n ≤
      coneInner (J.interpolate N z s) (J.interpolate N (fun v => z v ⊞₂ a v • n) s) := by
  let y := J.sectionOf N z
  let w := fun v => z v ⊞₂ a v • n
  have lower (v : OnePoint K) :
      J.probe v (z v) y + (a v : ℝ) * coneInner (J.interpolate N z s) n ≤ J.probe v (w v) y := by
    refine (add_le_add le_rfl ?_).trans (J.probe_box v (z v) (a v • n) y)
    rw [J.inner_eq_of_opposite N z s hn hz, Finset.mul_sum]
    refine le_trans ?_ (J.constant_test N z (a v • n))
    exact Finset.sum_le_sum fun u _ => (coneInner_smul_right (a v) (z u) n).ge
  have bound := (sub_le_sub_right (Finset.sum_le_sum (s := N) fun v _ => lower v)
    (J.cost y).toReal).trans ((J.supports N w y (J.finite N z)).trans (J.eval_inner s _ _))
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_sub_right_comm] at bound
  rw [NNReal.coe_sum, interpolate, J.eval_norm, ← J.attains N z]
  exact bound

-- Project 11 · P.M23016 · lines 57–63
/-- Shift by a possibly different nonnegative multiple at each node.
The sum of these multiples is the shift at every evaluation point. -/
theorem interpolate_shift (hn : n ⊞₂ n' = 0) (hz : ∀ v ∈ N, IsConeOrthogonal n n' (z v))
    (a : OnePoint K → ℝ≥0) :
    J.interpolate N (fun v => z v ⊞₂ a v • n) s =
      J.interpolate N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  let w := fun v => z v ⊞₂ a v • n
  let A := ∑ v ∈ N, a v
  have hw : ∀ v ∈ N, IsConeOrthogonal n n' (w v) :=
    fun v hv => (hz v hv).box hn ((opposite_self hn).smul_right _)
  have rev := (box_comm n' n).trans hn
  have undo := J.interpolate_congr N (fun v => w v ⊞₂ a v • n') z s fun v hv =>
    ((hz v hv).smul_left _).undo (opposite_smul hn (a v))
  have coord : coneInner (J.interpolate N w s) n =
      coneInner (J.interpolate N z s) n + (A : ℝ) * coneNorm n ^ 2 := by
    rw [J.inner_eq_of_opposite N w s hn hw, J.inner_eq_of_opposite N z s hn hz]
    simp only [A, NNReal.coe_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    dsimp only [w]
    rw [coneInner_comm _ n, coneInner_comm (z v) n,
      ((hz v hv).smul_left _).pair_shift (opposite_smul hn (a v)) ((opposite_self hn).smul_left _),
      coneInner_smul_right, coneInner_self]
  have neg : coneInner (J.interpolate N w s) n' = -coneInner (J.interpolate N w s) n :=
    eq_neg_of_add_eq_zero_left (IsConeOrthogonal.symm (J.interpolate_orthogonal N w s hn hw))
  have fwd := J.shift_lower N z s hn hz a
  have back := J.shift_lower N w s rev (fun v hv => (hw v hv).symm) a
  rw [undo, neg, coord, coneInner_comm (J.interpolate N w s) (J.interpolate N z s)] at back
  have pair := coneInner_add_le_box (J.interpolate N w s) (J.interpolate N z s) (A • n)
  rw [coneInner_smul_right, coord, coneInner_comm (J.interpolate N w s) (J.interpolate N z s)] at pair
  change J.interpolate N w s = J.interpolate N z s ⊞₂ A • n
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  rw [dist_sq_eq, coneNorm_box_sq, coneNorm_smul, coneInner_smul_right]
  dsimp only [A, w] at *
  linarith only [fwd, back, pair]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
