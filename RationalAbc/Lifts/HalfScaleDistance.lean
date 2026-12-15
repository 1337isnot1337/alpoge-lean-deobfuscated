import RationalAbc.Lifts.MetricCone

/-!
# Half-scale distance bound in a Hadamard metric cone

Reading edition of Alpöge–Anonymous–Claude, project 11, `P.M75696` (lines 11–41),
supplying the `half_scale_distance` leaf input of `Integration/Lifts.lean`.

Suppose `y` approximates `x` within error `e` in a complete CAT(0) metric cone `X`, and
the radial norm of `x` satisfies `c / 2 + e ≤ ‖x‖` for some `c > 0`. Moving radially to
the midpoint `(1 / 2) • y` reduces the distance to `x` by `‖y‖ / 2`, up to a purely
quadratic second-order error `e² / c`:

`dist ((1 / 2 : ℝ≥0) • y) x ≤ ‖x‖ - ‖y‖ / 2 + e² / c`.

The proof expands `4 · dist ((1 / 2) • y) x ^ 2` via radial homogeneity of the polar
pairing (`MetricCone.coneInner_smul_left`), obtaining the exact cone parallelogram identity
`4 · dist ((1 / 2) • y) x ^ 2 = 2‖x‖² - ‖y‖² + 2 · dist y x ^ 2`, and completes the square.
-/

open scoped NNReal

noncomputable section

namespace RationalAbcReading.Lifts

open MetricCone

section HalfScale

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

-- Project 11 · P.M75696 · lines 13–17
/-- Exact radial-midpoint distance identity on a Hadamard metric cone. -/
theorem four_mul_dist_half_sq (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 =
      2 * coneNorm x ^ 2 - coneNorm y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [dist_sq_eq, coneNorm_smul, coneInner_smul_left, hc, coneInner]
  ring

-- Project 11 · P.M75696 · lines 19–35
/-- Half-scale radial contraction: if `dist y x ≤ e` and `c / 2 + e ≤ ‖x‖` (`c > 0`), then
`dist ((1 / 2) • y) x ≤ ‖x‖ - ‖y‖ / 2 + e² / c`. -/
theorem dist_half_smul_le (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c)
    (hx : c / 2 + e ≤ coneNorm x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ coneNorm x - coneNorm y / 2 + e ^ 2 / c := by
  have h4 := four_mul_dist_half_sq x y
  have hr : coneNorm y ≤ coneNorm x + dist y x := coneNorm_le_add_dist y x
  have hd0 : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have hq0 : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * coneNorm x - coneNorm y := by linarith
  have hdsq : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hd0 hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤
      4 * (coneNorm x - coneNorm y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * coneNorm x - coneNorm y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA hq0]
    nlinarith [sq_nonneg (coneNorm x - coneNorm y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end HalfScale

-- Project 11 · P.M54950 · lines 47–48 (specification) and P.M75696 · lines 39–41 (proof)
/-- Predicate for the `half_scale_distance` leaf input of `Integration/Lifts.lean`. -/
def HalfScaleDistance : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X] (x y : X) (e c : ℝ),
    dist y x ≤ e → 0 < c → c / 2 + e ≤ coneNorm x →
    coneNorm y / 2 - e ^ 2 / c ≤ coneNorm x - dist ((1 / 2 : ℝ≥0) • y) x

/-- Proof of the `half_scale_distance` leaf input (`P.M75696`). -/
theorem half_scale_distance : HalfScaleDistance := fun x y e c hd hc hx => by
  have := dist_half_smul_le x y e c hd hc hx
  linarith

end RationalAbcReading.Lifts
