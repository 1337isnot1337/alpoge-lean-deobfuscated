/- Reading edition
Shows the trapezoid weight vanishes outside [1,x], its Mellin transform is continuous and
integrable along Re s = 2, and Mellin inversion recovers 2π times the weight at u.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.Z.ZeroSumsAndTrapezoidMellinWeight
import P.SpecialSubvarieties.T.TrapezoidWeightClosedFormMellin
import P.SpecialSubvarieties.T.TrapezoidMellinTransformBounds

namespace Deduction2
namespace Core
namespace NormBounds

open Complex Filter Topology MeasureTheory

private lemma trapezoidWeight_eq_zero_outside (x : ℝ) (hx : 2 ≤ x) (t : ℝ)
    (ht : t ∉ Set.Icc (1 : ℝ) x) : trapezoidWeight x t = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  unfold trapezoidWeight
  split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; rcases ht with h | h <;> linarith)

private lemma continuous_trapezoidMellin_line (x : ℝ) (hx : 2 ≤ x) :
    Continuous (fun t : ℝ => trapezoidMellin x (2 + t * I)) := by
  have hNeZeroNeNegOne : ∀ t : ℝ, (2 + t * I : ℂ) ≠ 0 ∧ (2 + t * I : ℂ) ≠ -1 := by
    intro t
    constructor
    · intro h
      have := congrArg Complex.re h
      simp at this
    · intro h
      have := congrArg Complex.re h
      norm_num at this
  have heq : (fun t : ℝ => trapezoidMellin x (2 + t * I)) = fun t : ℝ =>
      (((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ ((2 + t * I) + 1) + (x : ℂ) ^ ((2 + t * I) + 1)) /
        ((2 + t * I) * ((2 + t * I) + 1)) := by
    funext t
    exact trapezoidMellin_eq_closed_form x hx _ (hNeZeroNeNegOne t).1 (hNeZeroNeNegOne t).2
  rw [heq]
  have hc : Continuous (fun t : ℝ => (2 + t * I : ℂ) + 1) := by fun_prop
  have hx0 : (x : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  refine Continuous.div ?_ ?_ ?_
  · refine Continuous.add (Continuous.sub continuous_const
      (Continuous.mul continuous_const (hc.const_cpow (Or.inl two_ne_zero)))) ?_
    exact hc.const_cpow (Or.inl hx0)
  · fun_prop
  · intro t
    refine mul_ne_zero (hNeZeroNeNegOne t).1 ?_
    intro h
    have := congrArg Complex.re h
    norm_num at this

theorem integrable_trapezoidMellin_line (x : ℝ) (hx : 2 ≤ x) : Integrable (fun t : ℝ => trapezoidMellin x (2 + t * I)) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (x ^ 3 + 9 * x))
    (continuous_trapezoidMellin_line x hx).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have := norm_trapezoidMellin_le_line_two x hx t
  rw [div_eq_mul_inv] at this
  exact this

private lemma mellin_trapezoidWeight (x : ℝ) (hx : 2 ≤ x) (s : ℂ) :
    mellin (fun t : ℝ => ((trapezoidWeight x t : ℝ) : ℂ)) s = trapezoidMellin x s := by
  unfold mellin trapezoidMellin
  rw [intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ x)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun t (ht : t ∈ Set.Ioc (1 : ℝ) x) => (show (0 : ℝ) < t from lt_trans one_pos ht.1))]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [smul_eq_mul]
    ring
  · intro t ht
    have h0 : trapezoidWeight x t = 0 := by
      have hn : ¬ (1 < t ∧ t ≤ x) := ht.2
      unfold trapezoidWeight
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; exact hn ⟨by linarith, by linarith⟩)
    simp [h0]

theorem mellin_inversion_trapezoid (x : ℝ) (hx : 2 ≤ x) (u : ℝ) (hu : 0 < u) :
    ∫ t : ℝ, (u : ℂ) ^ (-(2 + t * I)) * trapezoidMellin x (2 + t * I) = 2 * Real.pi * (trapezoidWeight x u : ℂ) := by
  have hcont : Continuous (fun t : ℝ => ((trapezoidWeight x t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_trapezoidWeight x hx)
  have hf : MellinConvergent (fun t : ℝ => ((trapezoidWeight x t : ℝ) : ℂ)) ((2 : ℝ) : ℂ) := by
    unfold MellinConvergent
    have hFunEq : (fun t : ℝ => (t : ℂ) ^ (((2 : ℝ) : ℂ) - 1) • ((trapezoidWeight x t : ℝ) : ℂ)) =
        fun t : ℝ => (t : ℂ) * ((trapezoidWeight x t : ℝ) : ℂ) := by
      funext t
      norm_num
    rw [hFunEq]
    refine Integrable.integrableOn ?_
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := x)) fun t ht => ?_
    simp [trapezoidWeight_eq_zero_outside x hx t ht]
  have hFf : VerticalIntegrable (mellin (fun t : ℝ => ((trapezoidWeight x t : ℝ) : ℂ))) 2 := by
    unfold VerticalIntegrable
    simp only [mellin_trapezoidWeight x hx, Complex.ofReal_ofNat]
    exact integrable_trapezoidMellin_line x hx
  have key := mellinInv_mellin_eq 2 (fun t : ℝ => ((trapezoidWeight x t : ℝ) : ℂ)) hu hf hFf
    hcont.continuousAt
  simp only [mellinInv, mellin_trapezoidWeight x hx, Complex.ofReal_ofNat, smul_eq_mul,
    Complex.real_smul] at key
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_ne_zero
    exact_mod_cast mul_ne_zero two_ne_zero this
  rw [← key]
  push_cast
  rw [← mul_assoc, mul_one_div_cancel hπ, one_mul]

end NormBounds
end Core
end Deduction2
