import RationalAbc.Lifts.MetricCone
import Mathlib.Tactic.Linarith

/-!
# Distance comparison at two scales

Reading edition of Alpöge–Anonymous–Claude, MIT Project 11, `P.M50245`.

* `P.M50245`, lines 10–13 — polar pairing distance estimate (`w999721`).
* `P.M50245`, lines 18–45 — two-scale distance comparison (`w599500`).

The comparison takes the radial identities and pointwise pairing bounds as
explicit hypotheses, separating the metric-cone calculation from the
ambient lift construction.
-/

open scoped NNReal

noncomputable section

namespace RationalAbcReading.Lifts

open MetricCone

variable {X : Type*} [MetricSpace X] [MetricCone X]

-- Project 11 · P.M50245 · lines 10–13
/-- A lower bound on the polar pairing gives an upper bound on the
squared distance. -/
theorem dist_sq_le_of_coneInner_ge {u v : X} {d : ℝ}
    (h : coneNorm v ^ 2 - d * coneNorm v ≤ coneInner v u) :
    dist u v ^ 2 ≤
      coneNorm u ^ 2 - coneNorm v ^ 2 + 2 * d * coneNorm v := by
  unfold coneInner at h
  rw [dist_comm v u] at h
  linarith

-- Project 11 · P.M50245 · lines 18–45
/-- Compare two scales with squared radial norms `j * w` and `j * w'`.

The point `x` has scaled radial norm `l * b`. The norm of `y` is
controlled by the first scale. The polar pairing controls its distance
from the second scale.

The estimate applies to every Hadamard metric cone. The pointwise
argument only needs the metric cone structure. -/
theorem compare_scales {x y : X} {j : ℕ} {l : ℝ≥0}
    {a b w w' d ν : ℝ}
    (ha : a ^ 2 = (j : ℝ) * w)
    (hb : b ^ 2 = (j : ℝ) * w')
    (ha1 : a ≤ 1)
    (hb1 : b ≤ 1)
    (hd : 0 ≤ d)
    (hν : 0 ≤ ν)
    (hx : coneNorm x = (l : ℝ) * b)
    (hy : coneNorm y ≤ (l : ℝ) * a + ν + d)
    (hip : coneNorm x ^ 2 - d * coneNorm x ≤ coneInner x y) :
    dist y x ^ 2 ≤
      (l : ℝ) ^ 2 * ((j : ℝ) * (w - w')) +
        4 * (l : ℝ) * (d + ν) + (d + ν) ^ 2 := by
  have hl : 0 ≤ (l : ℝ) := l.2
  have hy0 : 0 ≤ coneNorm y := dist_nonneg
  have hdist := dist_sq_le_of_coneInner_ge hip
  rw [hx] at hdist
  have hsq : coneNorm y ^ 2 ≤ ((l : ℝ) * a + ν + d) ^ 2 :=
    pow_le_pow_left₀ hy0 hy 2
  have h₁ : 0 ≤ (l : ℝ) * (d + ν) * (1 - a) :=
    mul_nonneg (mul_nonneg hl (add_nonneg hd hν)) (sub_nonneg.mpr ha1)
  have h₂ : 0 ≤ (l : ℝ) * d * (1 - b) :=
    mul_nonneg (mul_nonneg hl hd) (sub_nonneg.mpr hb1)
  have h₃ : 0 ≤ (l : ℝ) * ν := mul_nonneg hl hν
  rw [mul_sub (j : ℝ) w w', ← ha, ← hb]
  nlinarith only [hdist, hsq, h₁, h₂, h₃]

end RationalAbcReading.Lifts

end
