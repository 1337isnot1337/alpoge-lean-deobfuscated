import RationalAbc.IntegralMoment

/-!
# Squared norm from a triangle of step lengths

For a filtration with integral jumps in [−R,R], summing the first
e + 1 level lengths measures the accumulated dimension through e.
Sum again from e = 0 to 2R − 1. A step at index i now occurs 2R − i
times. Express this weight as half of (2(R − i) − 1) + (2R + 1)
to recover a second moment and a first moment.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
variable {L : Type} [CompleteValuedLattice L] {R : ℕ} {x z : LatticeFiltration L}

-- Project 11 · P.M57948 · lines 96–103
-- Use the same partition of the integral as in IntegralLevels.firstMoment_sum.
theorem IntegralLevels.inner_sum (h : IntegralLevels x R) (y : LatticeFiltration L) :
    coneInner x y = -R * y.firstMoment +
      ∑ i ∈ Finset.range (2 * R), coneInner (indicatorFiltration (x.step (R - i))) y := by
  rw [neg_mul, neg_add_eq_sub, eq_sub_iff_add_eq]
  let g := fun a : ℝ => coneInner (indicatorFiltration (x.step a)) y - if a ≤ 0 then y.firstMoment else 0
  have step : ∀ a, g a = g (1 * ⌈a / 1⌉) := by
    intro a
    have same : (⌈a⌉ : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
    simp only [g, div_one, one_mul, same, ← h.1 a]
  have low : ∀ a ≤ -(R * (1 : ℝ)), g a = 0 := by
    intro a ha
    rw [mul_one] at ha
    simp only [g, h.bounded.low a ha, ite_eq_left (ha.trans (neg_nonpos.2 (Nat.cast_nonneg R))),
      coneInner_indicator_top, sub_self]
  have high : ∀ a > R * (1 : ℝ), g a = 0 := by
    intro a ha
    rw [mul_one] at ha
    simp only [g, h.bounded.high a ha, indicator_bot, coneInner_zero_left,
      ite_eq_right (not_le_of_gt (lt_of_le_of_lt (Nat.cast_nonneg R) ha)), sub_zero]
  have moment : coneInner x y =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, (coneInner (indicatorFiltration (x.step i)) y - if (i : ℝ) ≤ 0 then y.firstMoment else 0) := by
    rw [coneInner_eq_integral_steps]
    simpa only [g, mul_one, one_mul] using integral_grid_steps (r := R) one_pos step low high
  have count : (∑ i ∈ Finset.Ioc (-(R : ℤ)) R, if (i : ℝ) ≤ 0 then y.firstMoment else 0) =
      R * y.firstMoment := by
    have nonpos : (Finset.Ioc (-(R : ℤ)) R).filter (fun i : ℤ => (i : ℝ) ≤ 0) =
        Finset.Ioc (-(R : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, nonpos, Finset.sum_const, Int.card_Ioc, zero_sub, neg_neg,
      Int.toNat_natCast, nsmul_eq_mul]
  rw [moment, Finset.sum_sub_distrib, count, sub_add_cancel]
  symm
  apply Finset.sum_nbij' (fun i : ℕ => (R : ℤ) - i) (fun a : ℤ => ((R : ℤ) - a).toNat)
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at *
    omega
  · intro a ha
    simp only [Finset.mem_range, Finset.mem_Ioc] at *
    omega
  · intro i _
    omega
  · intro a ha
    simp only [Finset.mem_Ioc] at ha
    omega
  · intro i _
    simp

-- Project 11 · P.M57948 · lines 105–108
theorem IntegralLevels.indicator_sum (h : IntegralLevels z R) (S : L) :
    coneInner (indicatorFiltration S) z + R * val S =
      ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  simp only [coneInner_comm (indicatorFiltration S), h.inner_sum, coneInner_indicator_indicator,
    firstMoment_indicator, inf_comm S]
  ring

-- Project 11 · P.M57948 · lines 114–128
private theorem min_sum (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have col : ∑ i ∈ Finset.range n, f (min i n) = ∑ i ∈ Finset.range n, f i :=
      Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have row : ∑ i ∈ Finset.range n, f (min n i) = ∑ i ∈ Finset.range n, f i := by simpa only [min_comm] using col
    have shift : ∑ i ∈ Finset.range n, (2 * ((n + 1 : ℕ) - i : ℝ) - 1) * f i =
        ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i + 2 * ∑ i ∈ Finset.range n, f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih, col, row, shift, min_self]
    push_cast
    ring

-- Project 11 · P.M57948 · lines 130–147
theorem IntegralLevels.sq_sum (h : IntegralLevels z R) :
    coneNorm z ^ 2 = R ^ 2 * totalValue L + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) := by
  have meet : ∀ i k : ℕ, z.step (R - i) ⊓ z.step (R - k) = z.step (R - (min i k : ℕ)) := fun i k => by
    rcases le_total i k with hik | hik
    · rw [min_eq_left hik, inf_eq_left.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
    · rw [min_eq_right hik, inf_eq_right.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
  have row : ∀ i : ℕ, coneInner (indicatorFiltration (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), val (z.step (R - (min i k : ℕ))) - R * val (z.step (R - i)) := fun i => by
    simp only [← meet, ← h.indicator_sum, add_sub_cancel_right]
  have split : ∑ i ∈ Finset.range (2 * R), (2 * ((2 * R : ℕ) - i : ℝ) - 1) * val (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← coneInner_self, h.inner_sum]
  simp only [row, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [min_sum fun i => val (z.step (R - i)), split, ← h.firstMoment_sum]
  ring

-- Project 11 · P.M76341 · lines 31–41
theorem triangle_sum (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ fun j => ((n + 1 : ℕ) - j : ℝ) * a j,
      Finset.sum_range_succ a, ← add_assoc, ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

-- Project 11 · P.M17080 · lines 165–173
-- Apply the calculation of P.M07097 lines 56–66 directly to the
-- given filtration. This avoids building an auxiliary one-node model.
theorem IntegralLevels.triangle (h : IntegralLevels z R) :
    ∑ e ∈ Finset.range (2 * R), ∑ j ∈ Finset.range (e + 1), val (z.step (R - j)) =
      (coneNorm z ^ 2 + (2 * R + 1) * z.firstMoment + R * (R + 1) * totalValue L) / 2 := by
  have split : 2 * ∑ j ∈ Finset.range (2 * R), ((2 * R : ℕ) - j : ℝ) * val (z.step (R - j)) =
      ∑ j ∈ Finset.range (2 * R), (2 * (R - j : ℝ) - 1) * val (z.step (R - j)) +
        (2 * R + 1) * ∑ j ∈ Finset.range (2 * R), val (z.step (R - j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [triangle_sum, h.sq_sum]
  linear_combination split / 2 - (2 * R + 1) / 2 * h.firstMoment_sum

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
