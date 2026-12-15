import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import SzpiroRationals.CurveArea

/-!
# Integrability of the reciprocal of the cubic

Reading edition of all of project 10, `P.M45237` (lines 10–142).

`curveAreaIntegrable` proves `CurveAreaIntegrable`: for `W` over `ℂ` with `Δ ≠ 0`,
`x ↦ ‖twoCubic W x‖⁻¹` is `Integrable` on `ℂ`. By `twoCubic_eq_four_mul_roots`,
`twoCubic W t = 4 (t − x)(t − y)(t − z)` for distinct `x`, `y`, `z`. The function is bounded by
the sum of `‖(x − y)(x − z)‖⁻¹ · h (t − x)` and the two similar terms, where `h` is `‖t‖⁻¹` on the
closed ball of radius `1 + 3M` about `0` and `0` outside, with `M = ‖x‖ + ‖y‖ + ‖z‖`, plus
`16 (1 + ‖t‖)^(-3)`. Each of these is integrable.

The private lemmas of the source are public here so that the checker can compare their types.
-/

namespace SzpiroRationals

open MeasureTheory Metric

-- Project 10 · P.M45237 · lines 10–28
/-- For `W` over `ℂ` with `Δ ≠ 0`, there are pairwise distinct `x`, `y`, `z` with
`twoCubic W t = 4 (t − x)(t − y)(t − z)` for every `t`. -/
lemma twoCubic_eq_four_mul_roots (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    ∃ x y z : ℂ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ t : ℂ, twoCubic W t = 4 * (t - x) * (t - y) * (t - z) := by
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by
    simp [WeierstrassCurve.twoTorsionPolynomial]
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id ℂ) ha).1
    (IsAlgClosed.splits _)
  have hb := Cubic.b_eq_three_roots ha h3
  have hc := Cubic.c_eq_three_roots ha h3
  have hd := Cubic.d_eq_three_roots ha h3
  have hdisc := Cubic.discr_eq_prod_three_roots ha h3
  rw [WeierstrassCurve.twoTorsionPolynomial_discr] at hdisc
  simp only [RingHom.id_apply, WeierstrassCurve.twoTorsionPolynomial] at hb hc hd hdisc
  refine ⟨x, y, z, ?_, ?_, ?_, fun t => ?_⟩
  iterate 3
    · rintro rfl
      exact hΔ (by simpa using hdisc)
  unfold twoCubic
  linear_combination t ^ 2 * hb + t * hc + hd

-- Project 10 · P.M45237 · lines 30–56
/-- For pairwise distinct `x`, `y`, `z` and every `t`, `‖(t − x)(t − y)(t − z)‖⁻¹` is at most
`‖(x − y)(x − z)‖⁻¹ ‖t − x‖⁻¹ + ‖(y − x)(y − z)‖⁻¹ ‖t − y‖⁻¹ + ‖(z − x)(z − y)‖⁻¹ ‖t − z‖⁻¹`. -/
lemma inv_norm_cubic_le_sum {x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (t : ℂ) :
    ‖(t - x) * (t - y) * (t - z)‖⁻¹ ≤
      ‖(x - y) * (x - z)‖⁻¹ * ‖t - x‖⁻¹ + ‖(y - x) * (y - z)‖⁻¹ * ‖t - y‖⁻¹ +
        ‖(z - x) * (z - y)‖⁻¹ * ‖t - z‖⁻¹ := by
  by_cases ht : t = x ∨ t = y ∨ t = z
  · have h0 : ‖(t - x) * (t - y) * (t - z)‖⁻¹ = 0 := by
      rcases ht with rfl | rfl | rfl <;> simp
    rw [h0]
    positivity
  · push Not at ht
    have h1 : t - x ≠ 0 := sub_ne_zero.2 ht.1
    have h2 : t - y ≠ 0 := sub_ne_zero.2 ht.2.1
    have h3 : t - z ≠ 0 := sub_ne_zero.2 ht.2.2
    have h4 : x - y ≠ 0 := sub_ne_zero.2 hxy
    have h5 : x - z ≠ 0 := sub_ne_zero.2 hxz
    have h6 : y - z ≠ 0 := sub_ne_zero.2 hyz
    have h7 : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
    have h8 : z - x ≠ 0 := sub_ne_zero.2 hxz.symm
    have h9 : z - y ≠ 0 := sub_ne_zero.2 hyz.symm
    have key : ((t - x) * (t - y) * (t - z))⁻¹ =
        ((x - y) * (x - z))⁻¹ * (t - x)⁻¹ + ((y - x) * (y - z))⁻¹ * (t - y)⁻¹ +
          ((z - x) * (z - y))⁻¹ * (t - z)⁻¹ := by
      field_simp
      ring
    rw [← norm_inv, key]
    refine (norm_add₃_le).trans (le_of_eq ?_)
    simp only [norm_mul, norm_inv]

-- Project 10 · P.M45237 · lines 58–84
/-- If `1 + 2 (‖x‖ + ‖y‖ + ‖z‖) < ‖t‖`, then
`‖4 (t − x)(t − y)(t − z)‖⁻¹ ≤ 16 (1 + ‖t‖) ^ (-3)`. -/
lemma inv_norm_four_mul_cubic_le {x y z t : ℂ} (ht : 1 + 2 * (‖x‖ + ‖y‖ + ‖z‖) < ‖t‖) :
    ‖4 * (t - x) * (t - y) * (t - z)‖⁻¹ ≤ 16 * (1 + ‖t‖) ^ (-(3 : ℝ)) := by
  have hx0 := norm_nonneg x
  have hy0 := norm_nonneg y
  have hz0 := norm_nonneg z
  have hx : (1 + ‖t‖) / 4 ≤ ‖t - x‖ := by
    have := norm_sub_norm_le t x
    linarith
  have hy : (1 + ‖t‖) / 4 ≤ ‖t - y‖ := by
    have := norm_sub_norm_le t y
    linarith
  have hz : (1 + ‖t‖) / 4 ≤ ‖t - z‖ := by
    have := norm_sub_norm_le t z
    linarith
  have hpos : 0 < (1 + ‖t‖) / 4 := by positivity
  have h3 : ((1 + ‖t‖) / 4) ^ 3 ≤ ‖t - x‖ * ‖t - y‖ * ‖t - z‖ := by
    calc ((1 + ‖t‖) / 4) ^ 3 = (1 + ‖t‖) / 4 * ((1 + ‖t‖) / 4) * ((1 + ‖t‖) / 4) := by ring
      _ ≤ ‖t - x‖ * ‖t - y‖ * ‖t - z‖ := by gcongr
  have hrpow : (1 + ‖t‖) ^ (-(3 : ℝ)) = ((1 + ‖t‖) ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  have hnorm : ‖4 * (t - x) * (t - y) * (t - z)‖ = 4 * (‖t - x‖ * ‖t - y‖ * ‖t - z‖) := by
    simp only [norm_mul, Complex.norm_ofNat]
    ring
  rw [hrpow, hnorm, ← inv_inv (16 : ℝ), ← mul_inv]
  apply inv_anti₀ (by positivity)
  nlinarith

-- Project 10 · P.M45237 · lines 86–94
/-- For every real `ρ`, the function equal to `‖t‖⁻¹` on the closed ball of radius `ρ` about `0`
and to `0` outside is integrable on `ℂ`. -/
lemma integrable_indicator_inv_norm (ρ : ℝ) :
    Integrable ((closedBall (0 : ℂ) ρ).indicator fun t : ℂ => ‖t‖⁻¹) := by
  have hloc : LocallyIntegrable (fun t : ℂ => ‖t‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp) ?_ ?_
    · refine Filter.Eventually.of_forall fun t => ?_
      simp [Real.rpow_neg_one]
    · exact (continuous_norm.measurable.inv).aestronglyMeasurable
  exact (hloc.integrableOn_isCompact (isCompact_closedBall 0 ρ)).integrable_indicator
    measurableSet_closedBall

-- Project 10 · P.M45237 · lines 96–142
/-- `CurveAreaIntegrable` holds. -/
theorem curveAreaIntegrable : CurveAreaIntegrable := by
  intro W hΔ
  obtain ⟨x, y, z, hxy, hxz, hyz, hW⟩ := twoCubic_eq_four_mul_roots W hΔ
  set M := ‖x‖ + ‖y‖ + ‖z‖ with hM
  set h := (closedBall (0 : ℂ) (1 + 3 * M)).indicator fun t : ℂ => ‖t‖⁻¹ with hh
  have hint : Integrable h := integrable_indicator_inv_norm _
  have hnn : ∀ t, 0 ≤ h t := fun t =>
    Set.indicator_nonneg (fun _ _ => inv_nonneg.2 (norm_nonneg _)) t
  have hmajor : Integrable fun t : ℂ => (16 : ℝ) * (1 + ‖t‖) ^ (-(3 : ℝ)) :=
    (integrable_one_add_norm (by simp [Complex.finrank_real_complex]; norm_num)).const_mul 16
  refine Integrable.mono' (g := fun t => (‖(x - y) * (x - z)‖⁻¹ * h (t - x) +
      ‖(y - x) * (y - z)‖⁻¹ * h (t - y) + ‖(z - x) * (z - y)‖⁻¹ * h (t - z)) +
      16 * (1 + ‖t‖) ^ (-(3 : ℝ))) ?_ ?_ ?_
  · exact ((((hint.comp_sub_right x).const_mul _).add ((hint.comp_sub_right y).const_mul _)).add
      ((hint.comp_sub_right z).const_mul _)).add hmajor
  · have hc : Continuous fun t : ℂ => twoCubic W t := by
      unfold twoCubic
      fun_prop
    exact (hc.norm.measurable.inv).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    simp only [norm_inv, norm_norm, hW]
    have hx0 := norm_nonneg x
    have hy0 := norm_nonneg y
    have hz0 := norm_nonneg z
    have hmajor0 : 0 ≤ (16 : ℝ) * (1 + ‖t‖) ^ (-(3 : ℝ)) := by positivity
    by_cases ht : ‖t‖ ≤ 1 + 2 * M
    · have hindicator : ∀ e : ℂ, ‖e‖ ≤ M → h (t - e) = ‖t - e‖⁻¹ := by
        intro e he
        rw [hh, Set.indicator_of_mem]
        rw [mem_closedBall, dist_zero_right]
        have := norm_sub_le t e
        linarith
      rw [hindicator x (by linarith), hindicator y (by linarith), hindicator z (by linarith)]
      have h4 : ‖4 * (t - x) * (t - y) * (t - z)‖⁻¹ ≤ ‖(t - x) * (t - y) * (t - z)‖⁻¹ := by
        rw [mul_assoc, mul_assoc, norm_mul, Complex.norm_ofNat, mul_inv, ← mul_assoc]
        have := inv_nonneg.2 (norm_nonneg ((t - x) * (t - y) * (t - z)))
        nlinarith
      linarith [inv_norm_cubic_le_sum hxy hxz hyz t]
    · push Not at ht
      have := inv_norm_four_mul_cubic_le (x := x) (y := y) (z := z) ht
      have := hnn (t - x)
      have := hnn (t - y)
      have := hnn (t - z)
      have : 0 ≤ ‖(x - y) * (x - z)‖⁻¹ * h (t - x) := by positivity
      have : 0 ≤ ‖(y - x) * (y - z)‖⁻¹ * h (t - y) := by positivity
      have : 0 ≤ ‖(z - x) * (z - y)‖⁻¹ * h (t - z) := by positivity
      linarith

end SzpiroRationals
