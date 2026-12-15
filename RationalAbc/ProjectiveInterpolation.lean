import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Basic.ENNReal.Real

/-!
# A variational estimate for interpolation on a projective line

The global cone `Y` carries a cost and can be evaluated in the fibre
cone `X` at any point. To prescribe values on a finite set, sum the
local pairings with those values and subtract the global cost.
A global section supports this functional with equality at itself.

We assume the archive's variational and evaluation laws. They imply
uniqueness, the norm and pairing bounds, and the estimate on disjoint
sets. Constructing the global cone and its interpolant is separate.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal ENNReal
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

/-- Inputs from the projective construction. In the archive, `sectionOf`
is a limit in a cone of filtrations. We retain only the laws used below. -/
structure ProjectiveInterpolation (K X Y : Type)
    [MetricSpace X] [MetricCone X] [HadamardSpace X] [MetricSpace Y] [MetricCone Y] where
  -- Project 11 · P.M82523 · lines 18–26
  evaluate : OnePoint K → Y → X
  constant : X → Y
  probe : OnePoint K → X → Y → ℝ
  cost : Y → ℝ≥0∞
  -- Project 11 · P.M41177 · lines 64–66
  eval_norm : ∀ s y, coneNorm (evaluate s y) = coneNorm y
  eval_inner : ∀ s y y', coneInner y y' ≤ coneInner (evaluate s y) (evaluate s y')
  -- Project 11 · P.M41177 · lines 75–78
  eval_const : ∀ s x, evaluate s (constant x) = x
  cost_const : ∀ x, cost (constant x) = 0
  -- Project 11 · P.M77331 · lines 18–21
  probe_const : ∀ v x u, probe v x (constant u) = coneInner x u
  probe_zero : ∀ v y, probe v 0 y = 0
  -- Project 11 · P.M77331 · lines 27–29
  probe_box : ∀ v x u y, probe v x y + coneInner (constant u) y ≤ probe v (x ⊞₂ u) y
  -- Project 11 · P.M77331 · lines 36–37
  probe_sub : ∀ v x x' y, probe v x y - probe v x' y ≤ dist x x' * coneNorm y
  -- Project 11 · P.M81457 · lines 16–18
  sectionOf : Finset (OnePoint K) → (OnePoint K → X) → Y
  -- Project 11 · P.M95702 · lines 39–42
  -- Project 11 · P.M81457 · lines 32–33
  finite : ∀ N z, cost (sectionOf N z) ≠ ∞
  supports : ∀ N z y, cost y ≠ ∞ →
    ∑ v ∈ N, probe v (z v) y - (cost y).toReal ≤ coneInner y (sectionOf N z)
  attains : ∀ N z, ∑ v ∈ N, probe v (z v) (sectionOf N z) - (cost (sectionOf N z)).toReal =
    coneNorm (sectionOf N z) ^ 2
  -- Project 11 · P.M81457 · lines 64–66
  off_nodes : ∀ (N : Finset (OnePoint K)) z, 2 ≤ N.card → ∀ v, v ∉ N → ∀ ξ : ℝ≥0, (N.card : ℝ) - 2 ≤ ξ → ξ ≠ 0 →
    ∀ y, coneInner (sectionOf N z) y / ξ ≤ probe v (ξ⁻¹ • evaluate v (sectionOf N z)) y

namespace ProjectiveInterpolation

variable {K X Y : Type} [MetricSpace X] [MetricCone X] [HadamardSpace X]
  [MetricSpace Y] [MetricCone Y] (J : ProjectiveInterpolation K X Y)

-- Project 11 · P.M81457 · lines 28–31
def interpolate (N : Finset (OnePoint K)) (z : OnePoint K → X) (s : OnePoint K) : X :=
  J.evaluate s (J.sectionOf N z)

-- Project 11 · P.M12300 · lines 43–45
-- Here uniqueness follows from the supporting inequalities in both directions.
/-- Only the data at the nodes affect the result. -/
theorem interpolate_congr (N : Finset (OnePoint K)) (z z' : OnePoint K → X)
    (s : OnePoint K) (h : ∀ v ∈ N, z v = z' v) :
    J.interpolate N z s = J.interpolate N z' s := by
  have eq (y : Y) : ∑ v ∈ N, J.probe v (z v) y = ∑ v ∈ N, J.probe v (z' v) y :=
    Finset.sum_congr rfl fun v hv => by rw [h v hv]
  have a := J.supports N z' _ (J.finite N z)
  have b := J.supports N z _ (J.finite N z')
  rw [← eq, J.attains] at a
  rw [eq, J.attains, coneInner_comm] at b
  apply congrArg (J.evaluate s)
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq]
  linarith only [a, b, sq_nonneg (dist (J.sectionOf N z) (J.sectionOf N z')),
    dist_sq_eq (J.sectionOf N z) (J.sectionOf N z')]

-- Project 11 · P.M95702 · lines 35–36
theorem constant_test (N : Finset (OnePoint K)) (z : OnePoint K → X) (u : X) :
    ∑ v ∈ N, coneInner (z v) u ≤ coneInner (J.constant u) (J.sectionOf N z) := by
  have h := J.supports N z (J.constant u) (by simp [J.cost_const])
  simpa only [J.probe_const, J.cost_const, ENNReal.toReal_zero, sub_zero] using h

-- Project 11 · P.M12300 · lines 59–61
theorem inner_le (N : Finset (OnePoint K)) (z : OnePoint K → X) (s : OnePoint K) (u : X) :
    ∑ v ∈ N, coneInner (z v) u ≤ coneInner (J.interpolate N z s) u := by
  have h := (J.constant_test N z u).trans (J.eval_inner s _ _)
  rw [J.eval_const, coneInner_comm] at h
  exact h

-- Project 11 · P.M49599 · lines 38–48
/-- The difference between the sum of the input norms and the output
norm controls the cost of the supporting section. -/
theorem cost_le (N : Finset (OnePoint K)) (z : OnePoint K → X) :
    (J.cost (J.sectionOf N z)).toReal ≤
      coneNorm (J.sectionOf N z) * (∑ v ∈ N, coneNorm (z v) - coneNorm (J.sectionOf N z)) := by
  have h : ∑ v ∈ N, J.probe v (z v) (J.sectionOf N z) ≤
      ∑ v ∈ N, coneNorm (J.sectionOf N z) * coneNorm (z v) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have e := J.probe_sub v (z v) 0 (J.sectionOf N z)
    rw [J.probe_zero, sub_zero, mul_comm] at e
    exact e
  rw [← Finset.mul_sum] at h
  linarith only [h, J.attains N z]

-- Project 11 · P.M12300 · lines 57–58
-- Use nonnegativity of the cost instead of the archive's distance estimate.
theorem norm_le (N : Finset (OnePoint K)) (z : OnePoint K → X) (s : OnePoint K) :
    coneNorm (J.interpolate N z s) ≤ ∑ v ∈ N, coneNorm (z v) := by
  rw [interpolate, J.eval_norm]
  have hs := Finset.sum_nonneg (s := N) (fun v _ => coneNorm_nonneg (z v))
  by_contra! h
  exact (mul_neg_of_pos_of_neg (hs.trans_lt h) (sub_neg.mpr h)).not_ge
    (ENNReal.toReal_nonneg.trans (J.cost_le N z))

-- Project 11 · P.M49599 · lines 20–62
/-- Test a second interpolant against the first. The pointwise estimate
uses disjointness to apply the off-node inequality at every node of `N`.
The proof does not need the mean-zero premises of the archive statement. -/
theorem disjoint_test {N N' : Finset (OnePoint K)} (hd : Disjoint N N') (h3 : 3 ≤ N'.card)
    (a r q : OnePoint K → X) (ξ : ℝ≥0) (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (coneNorm (J.interpolate N' q s) ^ 2 / ξ -
        dist (a v) (ξ⁻¹ • J.interpolate N' q v) * coneNorm (J.interpolate N' q s) +
        ∑ t ∈ N', coneInner (q t) (r v)) -
      coneNorm (J.interpolate N' q s) * (∑ t ∈ N', coneNorm (q t) - coneNorm (J.interpolate N' q s)) ≤
    coneInner (J.interpolate N (fun v => a v ⊞₂ r v) s) (J.interpolate N' q s) := by
  have hξ0 : ξ ≠ 0 := by
    have h3' : (3 : ℝ) ≤ N'.card := by exact_mod_cast h3
    rintro rfl
    simp at hξ
    linarith
  let z := fun v => a v ⊞₂ r v
  let y := J.sectionOf N' q
  have step : ∀ v ∈ N, coneNorm y ^ 2 / ξ -
      dist (a v) (ξ⁻¹ • J.interpolate N' q v) * coneNorm y +
      ∑ t ∈ N', coneInner (q t) (r v) ≤ J.probe v (z v) y := by
    intro v hv
    have low := J.off_nodes N' q (by omega) v (Finset.disjoint_left.mp hd hv) ξ hξ hξ0 y
    change coneInner y y / ξ ≤ J.probe v (ξ⁻¹ • J.interpolate N' q v) y at low
    rw [coneInner_self] at low
    have err := J.probe_sub v (ξ⁻¹ • J.interpolate N' q v) (a v) y
    rw [dist_comm] at err
    have remainder : ∑ t ∈ N', coneInner (q t) (r v) ≤ coneInner (J.constant (r v)) y :=
      J.constant_test N' q (r v)
    dsimp only [z]
    linarith only [low, err, remainder, J.probe_box v (a v) (r v) y]
  have support := (J.supports N z y (J.finite N' q)).trans (J.eval_inner s _ _)
  rw [coneInner_comm] at support
  unfold interpolate
  rw [J.eval_norm]
  exact (sub_le_sub (Finset.sum_le_sum step) (J.cost_le N' q)).trans support

end ProjectiveInterpolation

end RationalAbcReading.Preliminary.Exchange
