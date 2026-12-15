import RationalAbc.IntegralMoment

/-!
# From integer cut errors to distance

Project 11, P.M35098:89–110. Take two filtrations with integral levels
and equal first moments. In the application, x is interpolated after
reduction and y is reduced after interpolation.

At each active level R−j we need an upper bound on the relative value
of x against y. The reverse direction follows in the integral from
the first moments. This accounts for one factor of two. The other
comes from bounding the spread of the levels by 2R.

The comparison of the individual cuts, P.M35098:70–87, is a hypothesis.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence

open MeasureTheory LinearSystems LinearSystems.LatticeFiltration LinearSystems.ValuedLattice
open Preliminary.Exchange.ProjectiveInterpolation

-- P.M24916:128–137. The last active cut is −R+1.
private theorem sum_at_cuts (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem distance_of_cuts {L : Type} [CompleteValuedLattice L] {x y : LatticeFiltration L}
    {R : ℕ} (hx : IntegralLevels x R) (hy : IntegralLevels y R)
    (mean : x.firstMoment = y.firstMoment) (gap : ℕ → ℝ)
    (cut : ∀ j < 2 * R, rel (x.step (R - j)) (y.step (R - j)) ≤ gap (j + 1)) :
    dist y x ^ 2 ≤ 4 * R * ∑ j ∈ Finset.range (2 * R), gap (j + 1) := by
  have l1 : ∫ a, rel (x.step a) (y.step a) ≤ ∑ j ∈ Finset.range (2 * R), gap (j + 1) := by
    rw [integral_grid_steps (f := fun a => rel (x.step a) (y.step a)) one_pos (r := R)
      (fun a => by simp only [div_one, one_mul, ← hx.1 a, ← hy.1 a])
      (fun a ha => relative_zero (by rw [hy.bounded.low a (mul_one (R : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => relative_zero (by rw [hx.bounded.high a (mul_one (R : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [sum_at_cuts R fun a => rel (x.step a) (y.step a)]
    exact Finset.sum_le_sum fun j hj => cut j (Finset.mem_range.mp hj)
  have law := (sq_bounds_of_boundedLevels hx.bounded hy.bounded).1
  rw [integral_abs_sub_of_firstMoment_eq mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (R.cast_nonneg (α := ℝ))]

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
