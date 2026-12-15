import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import SzpiroRationals.CurveArea

/-!
# A lower bound for `curveArea`

Reading edition of all of project 10, `P.M21472` (lines 10–96).

`curveAreaLowerBound_of_integrable` proves `IntegrableImpliesCurveAreaLowerBound`: if
`x ↦ ‖twoCubic W x‖⁻¹` is integrable for every `W` over `ℂ` with `Δ ≠ 0`, then
`invariantMax W ^ (-1/6) ≤ curveArea W` for each such `W`. Since `Δ ≠ 0`, `c₄` and `c₆` are not
both `0`, so `invariantMax W > 0`. With `R = invariantMax W ^ (1/6)`, `‖c₄‖ ≤ R²` and `‖c₆‖ ≤ R³`,
and `norm_twoCubic_le_on_ball` gives `‖twoCubic W x‖ ≤ 5 R³` on the open ball of radius `R` about
`−b₂/12`. The integral of `‖twoCubic W x‖⁻¹` over `ℂ` is at least its integral over that ball,
which is at least `volume` of the ball, `π R²`, times `(5 R³)⁻¹`, that is `(π/5) R⁻¹`. Then
`curveArea W ≥ (2π/5) R⁻¹ ≥ R⁻¹ = invariantMax W ^ (-1/6)` since `π > 3`.

The private lemmas of the source are public here so that the checker can compare their types.
-/

namespace SzpiroRationals

open MeasureTheory Metric Polynomial

-- Project 10 · P.M21472 · lines 10–13
/-- For `W` over `ℂ` and every `u`,
`twoCubic W (u − b₂/12) = 4 u³ − (c₄/12) u − c₆/216`. -/
lemma twoCubic_shift (W : WeierstrassCurve ℂ) (u : ℂ) :
    twoCubic W (u - W.b₂ / 12) = 4 * u ^ 3 - W.c₄ / 12 * u - W.c₆ / 216 := by
  simp only [twoCubic, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

-- Project 10 · P.M21472 · lines 15–28
/-- For `W` over `ℂ`, `twoCubic W x ≠ 0` for almost every `x` (for `volume`). -/
lemma twoCubic_ne_zero_ae (W : WeierstrassCurve ℂ) : ∀ᵐ x : ℂ, twoCubic W x ≠ 0 := by
  set p : ℂ[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ with hpdef
  have hp : p ≠ 0 := by
    intro h
    have h3 := congrArg (fun q : ℂ[X] ↦ q.coeff 3) h
    simp [hpdef] at h3
  have hroots : {x : ℂ | twoCubic W x = 0} = {x | IsRoot p x} := by
    ext x
    simp [hpdef, twoCubic]
  have hvolume : volume {x : ℂ | twoCubic W x = 0} = 0 := by
    rw [hroots]
    exact (finite_setOfPred_isRoot hp).measure_zero _
  rw [ae_iff]
  simpa using hvolume

-- Project 10 · P.M21472 · lines 30–48
/-- For `W` over `ℂ`, `0 < R`, `‖c₄‖ ≤ R²` and `‖c₆‖ ≤ R³`, every `x` in the open ball of
radius `R` about `−b₂/12` satisfies `‖twoCubic W x‖ ≤ 5 R³`. -/
lemma norm_twoCubic_le_on_ball (W : WeierstrassCurve ℂ) {R : ℝ} (hR : 0 < R)
    (hc₄ : ‖W.c₄‖ ≤ R ^ 2) (hc₆ : ‖W.c₆‖ ≤ R ^ 3) {x : ℂ} (hx : x ∈ ball (-(W.b₂ / 12)) R) :
    ‖twoCubic W x‖ ≤ 5 * R ^ 3 := by
  set u := x + W.b₂ / 12 with hudef
  have hu : ‖u‖ ≤ R := by
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hx
    exact hx.le
  have hxu : x = u - W.b₂ / 12 := by rw [hudef]; ring
  rw [hxu, twoCubic_shift]
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hu3 : ‖u‖ ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hu0 hu 3
  have hc₄u : ‖W.c₄‖ * ‖u‖ ≤ R ^ 2 * R := mul_le_mul hc₄ hu hu0 (by positivity)
  calc ‖4 * u ^ 3 - W.c₄ / 12 * u - W.c₆ / 216‖
      ≤ ‖4 * u ^ 3‖ + ‖W.c₄ / 12 * u‖ + ‖W.c₆ / 216‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ = 4 * ‖u‖ ^ 3 + ‖W.c₄‖ * ‖u‖ / 12 + ‖W.c₆‖ / 216 := by
        simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat]
        ring
    _ ≤ 5 * R ^ 3 := by nlinarith [pow_pos hR 3]

-- Project 10 · P.M21472 · lines 50–96
/-- `IntegrableImpliesCurveAreaLowerBound` holds. -/
theorem curveAreaLowerBound_of_integrable : IntegrableImpliesCurveAreaLowerBound := by
  intro hint W hΔ
  have hS : 0 < invariantMax W := by
    by_contra hlt
    have hle := not_lt.1 hlt
    have h₄ : ‖W.c₄‖ ^ 3 = 0 :=
      le_antisymm ((le_max_left _ _).trans hle) (by positivity)
    have h₆ : ‖W.c₆‖ ^ 2 = 0 :=
      le_antisymm ((le_max_right _ _).trans hle) (by positivity)
    have hc₄ : W.c₄ = 0 := norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h₄)
    have hc₆ : W.c₆ = 0 := norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h₆)
    apply hΔ
    have h := W.c_relation
    rw [hc₄, hc₆] at h
    linear_combination h / 1728
  set R := invariantMax W ^ (1 / 6 : ℝ) with hRdef
  have hR : 0 < R := Real.rpow_pos_of_pos hS _
  have hR6 : R ^ 6 = invariantMax W := by
    rw [hRdef, ← Real.rpow_natCast, ← Real.rpow_mul hS.le]
    norm_num
  have hc₄ : ‖W.c₄‖ ≤ R ^ 2 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [← pow_mul, hR6]
    exact le_max_left _ _
  have hc₆ : ‖W.c₆‖ ≤ R ^ 3 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
    rw [← pow_mul, hR6]
    exact le_max_right _ _
  have hinv : invariantMax W ^ (-(1 / 6 : ℝ)) = R⁻¹ := Real.rpow_neg hS.le _
  have hf : Integrable fun x : ℂ ↦ ‖twoCubic W x‖⁻¹ := hint W hΔ
  have hdisc : ∫ _ in ball (-(W.b₂ / 12)) R, (5 * R ^ 3)⁻¹ ≤
      ∫ x in ball (-(W.b₂ / 12)) R, ‖twoCubic W x‖⁻¹ := by
    refine setIntegral_mono_on_ae (integrableOn_const measure_ball_lt_top.ne) hf.integrableOn
      measurableSet_ball ?_
    filter_upwards [twoCubic_ne_zero_ae W] with x hx hxb
    exact inv_anti₀ (norm_pos_iff.2 hx) (norm_twoCubic_le_on_ball W hR hc₄ hc₆ hxb)
  have hintegral : ∫ x in ball (-(W.b₂ / 12)) R, ‖twoCubic W x‖⁻¹ ≤ ∫ x, ‖twoCubic W x‖⁻¹ :=
    setIntegral_le_integral hf (ae_of_all _ fun x ↦ inv_nonneg.2 (norm_nonneg _))
  rw [setIntegral_const, measureReal_def, Complex.volume_ball, smul_eq_mul] at hdisc
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
    ENNReal.coe_toReal, NNReal.coe_real_pi] at hdisc
  have hratio : R ^ 2 * Real.pi * (5 * R ^ 3)⁻¹ = Real.pi / 5 * R⁻¹ := by
    field_simp
  rw [hratio] at hdisc
  rw [hinv, curveArea]
  have hRinv : 0 < R⁻¹ := inv_pos.2 hR
  nlinarith [Real.pi_gt_three]

end SzpiroRationals
