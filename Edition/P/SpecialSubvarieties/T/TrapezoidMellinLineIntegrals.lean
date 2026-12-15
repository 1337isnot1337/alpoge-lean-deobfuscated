/- Reading edition
Computes integrals of the trapezoid Mellin transform along Re s = 2, showing the plain
integral vanishes and dividing by s − ρ yields 2π times the transform at ρ when Re ρ < 2.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.T.TrapezoidWeightClosedFormMellin
import P.SpecialSubvarieties.T.TrapezoidMellinTransformBounds
import P.SpecialSubvarieties.T.TrapezoidMellinInversion

namespace Deduction2
namespace Core
namespace NormBounds

open Complex Filter Topology MeasureTheory

theorem integral_trapezoidMellin_line_eq_zero (x : ℝ) (hx : 2 ≤ x) : ∫ t : ℝ, trapezoidMellin x (2 + t * I) = 0 := by
  have h := mellin_inversion_trapezoid x hx 1 one_pos
  simp only [ofReal_one, one_cpow, one_mul] at h
  rw [h]
  simp [trapezoidWeight]

theorem integrable_trapezoidMellin_div (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    Integrable (fun t : ℝ => trapezoidMellin x (2 + t * I) / (2 + t * I - ρ)) := by
  have hδ : 0 < 2 - ρ.re := by linarith
  have hNormLower : ∀ t : ℝ, 2 - ρ.re ≤ ‖2 + t * I - ρ‖ := by
    intro t
    have h := Complex.re_le_norm (2 + t * I - ρ)
    simpa using h
  have hNeZero : ∀ t : ℝ, 2 + t * I - ρ ≠ 0 := by
    intro t h
    have := hNormLower t
    rw [h, norm_zero] at this
    linarith
  refine ((integrable_trapezoidMellin_line x hx).norm.div_const (2 - ρ.re)).mono' ?_ ?_
  · simp_rw [div_eq_mul_inv]
    exact (integrable_trapezoidMellin_line x hx).aestronglyMeasurable.mul
      ((Continuous.inv₀ (by fun_prop) hNeZero).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hNormLower t)

private lemma re_shift_sub_one (ρ : ℂ) (t : ℝ) : (ρ - (2 + t * I) - 1).re = ρ.re - 3 := by
  simp
  ring

private lemma integral_cpow_Ioi_eq_inv (ρ : ℂ) (hρ : ρ.re < 2) (t : ℝ) :
    ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (ρ - (2 + t * I) - 1) = 1 / (2 + t * I - ρ) := by
  rw [integral_Ioi_cpow_of_lt (by rw [re_shift_sub_one]; linarith) one_pos]
  rw [show ρ - (2 + t * I) - 1 + 1 = -(2 + t * I - ρ) by ring]
  simp only [ofReal_one, one_cpow]
  rw [neg_div, ← div_neg]
  ring

theorem integral_trapezoidMellin_div_eq (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    ∫ t : ℝ, trapezoidMellin x (2 + t * I) / (2 + t * I - ρ) = 2 * Real.pi * trapezoidMellin x ρ := by
  have hint : Integrable (Function.uncurry fun (t u : ℝ) =>
      trapezoidMellin x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    have hg : Integrable (fun t : ℝ => ‖trapezoidMellin x (2 + t * I)‖) := (integrable_trapezoidMellin_line x hx).norm
    have hh : Integrable (fun u : ℝ => u ^ (ρ.re - 3)) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine (hg.mul_prod hh).mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => trapezoidMellin x (2 + z.1 * I))
          ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) :=
        (integrable_trapezoidMellin_line x hx).aestronglyMeasurable.comp_fst
      have h2 : Measurable (fun z : ℝ × ℝ => (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)) := by
        fun_prop
      exact h1.mul h2.aestronglyMeasurable
    · have hae : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))),
          z.2 ∈ Set.Ioi (1 : ℝ) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae] with z hz
      have hz2Pos : (0 : ℝ) < z.2 := lt_trans one_pos hz
      show ‖trapezoidMellin x (2 + z.1 * I) * (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)‖ ≤
        ‖trapezoidMellin x (2 + z.1 * I)‖ * z.2 ^ (ρ.re - 3)
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hz2Pos, re_shift_sub_one]
  have hIntegralEq : (∫ t : ℝ, trapezoidMellin x (2 + t * I) / (2 + t * I - ρ)) =
      ∫ t : ℝ, ∫ u in Set.Ioi (1 : ℝ), trapezoidMellin x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) := by
    congr 1
    ext t
    rw [integral_const_mul, integral_cpow_Ioi_eq_inv ρ hρ t, mul_one_div]
  have hIntegralForm : ∀ u ∈ Set.Ioi (1 : ℝ),
      (∫ t : ℝ, trapezoidMellin x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1)) =
        2 * Real.pi * ((trapezoidWeight x u : ℂ) * (u : ℂ) ^ (ρ - 1)) := by
    intro u hu
    have huPos : (0 : ℝ) < u := lt_trans one_pos hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast huPos.ne'
    have hIntegrand : ∀ t : ℝ, trapezoidMellin x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) =
        (u : ℂ) ^ (ρ - 1) * ((u : ℂ) ^ (-(2 + t * I)) * trapezoidMellin x (2 + t * I)) := by
      intro t
      rw [show ρ - (2 + t * I) - 1 = (ρ - 1) + -(2 + t * I) by ring, cpow_add _ _ hu0]
      ring
    simp_rw [hIntegrand]
    rw [integral_const_mul, mellin_inversion_trapezoid x hx u huPos]
    ring
  have hW : ∀ u ∈ Set.Ioi (1 : ℝ) \ Set.Ioc 1 x, (trapezoidWeight x u : ℂ) * (u : ℂ) ^ (ρ - 1) = 0 := by
    intro u ⟨hu1, hu2⟩
    have hxLtU : x < u := by
      by_contra h
      exact hu2 ⟨hu1, not_lt.mp h⟩
    have : trapezoidWeight x u = 0 := by
      unfold trapezoidWeight
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp only [Set.mem_Ioi] at hu1; linarith)
    simp [this]
  rw [hIntegralEq, integral_integral_swap hint, setIntegral_congr_fun measurableSet_Ioi hIntegralForm,
    integral_const_mul,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self hW,
    trapezoidMellin, intervalIntegral.integral_of_le (by linarith)]

end NormBounds
end Core
end Deduction2
