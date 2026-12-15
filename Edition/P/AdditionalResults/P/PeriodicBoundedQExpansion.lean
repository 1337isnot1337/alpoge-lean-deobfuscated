/- Reading edition
Extends a holomorphic function by zero off the upper half plane, checks periodicity,
differentiability and boundedness, and proves bounded period one holomorphic functions
factor through e^{2πiu} on the unit disc.
-/

import Mathlib
import P.AdditionalResults.P.PeriodicBoundedExpansionStatement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I.PeriodicQExpansion

open Metric Filter Function Complex

noncomputable def extendByZero13 (f : ℂ → ℂ) : ℂ → ℂ := fun u => if 0 < u.im then f u else 0

theorem extendByZero_periodic (f : ℂ → ℂ) (hper : ∀ u ∈ ModularUnlikelyIntersections.upperHalf, f (u + 1) = f u) :
    Periodic (extendByZero13 f) 1 := by
  intro u
  have hMapAux4 : (u + 1).im = u.im := by simp
  unfold extendByZero13
  rw [hMapAux4]
  split_ifs with h
  · exact hper u h
  · rfl

theorem extendByZero_of_upper (f : ℂ → ℂ) {u : ℂ} (hu : u ∈ ModularUnlikelyIntersections.upperHalf) : extendByZero13 f u = f u := by
  have h : 0 < u.im := hu
  simp [extendByZero13, h]

theorem extendByZero_differentiableAt (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ModularUnlikelyIntersections.upperHalf) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (extendByZero13 f) u := by
  have hopen : IsOpen ModularUnlikelyIntersections.upperHalf := isOpen_lt continuous_const Complex.continuous_im
  have hmem : ModularUnlikelyIntersections.upperHalf ∈ nhds u := hopen.mem_nhds hu
  have hfu : DifferentiableAt ℂ f u := (hf u hu).differentiableAt hmem
  refine hfu.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with v hWitness
  exact extendByZero_of_upper f hWitness

theorem norm_extendByZero_le (f : ℂ → ℂ) (K : ℝ) (hper : ∀ u ∈ ModularUnlikelyIntersections.upperHalf, f (u + 1) = f u)
    (hb : ∀ u ∈ ModularUnlikelyIntersections.upperHalf, |u.re| ≤ 1 → ‖f u‖ ≤ K) (u : ℂ) : ‖extendByZero13 f u‖ ≤ max K 0 := by
  by_cases h : 0 < u.im
  · have hp := extendByZero_periodic f hper
    have e1 : extendByZero13 f (u - (⌊u.re⌋ : ℤ) * 1) = extendByZero13 f u := hp.sub_int_mul_eq ⌊u.re⌋
    rw [← e1]
    have hWitness : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im = u.im := by simp
    have hReFract : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).re = Int.fract u.re := by
      show _ = u.re - (⌊u.re⌋ : ℝ)
      simp
    have hmem : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1) ∈ ModularUnlikelyIntersections.upperHalf := by
      show 0 < (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im
      rw [hWitness]; exact h
    rw [extendByZero_of_upper f hmem]
    refine le_trans (hb _ hmem ?_) (le_max_left _ _)
    rw [hReFract, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · simp [extendByZero13, h]

end ModularUnlikelyIntersections.I.PeriodicQExpansion

namespace ModularUnlikelyIntersections.I

open Metric Filter Function Complex ModularUnlikelyIntersections.I.PeriodicQExpansion

theorem periodic_q_expansion_exists : ModularUnlikelyIntersections.I.VanishingViaDecay.PeriodicBoundedQExpansion := by
  intro f K hf hper hb
  have hp := extendByZero_periodic f hper
  have hh : (0 : ℝ) < 1 := one_pos
  have hImPos : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))
  have h_hol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (extendByZero13 f) z := by
    filter_upwards [hImPos] with z hz
    exact extendByZero_differentiableAt f hf hz
  have h_bd : Filter.BoundedAtFilter (comap Complex.im atTop) (extendByZero13 f) := by
    refine Asymptotics.IsBigO.of_bound (max K 0) (Eventually.of_forall fun z => ?_)
    simpa using norm_extendByZero_le f K hper hb z
  refine ⟨Periodic.cuspFunction 1 (extendByZero13 f), ?_, ?_⟩
  · intro q hq
    refine DifferentiableAt.differentiableWithinAt ?_
    have hqNormLt : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    by_cases hqPos2 : q = 0
    · subst hqPos2
      exact Periodic.differentiableAt_cuspFunction_zero hh hp h_hol h_bd
    · have hMapAux4 : 0 < (Periodic.invQParam 1 q).im := by
        rw [Periodic.im_invQParam]
        have hLogNeg : Real.log ‖q‖ < 0 :=
          Real.log_neg (norm_pos_iff.mpr hqPos2) hqNormLt
        have hpi := Real.pi_pos
        have : -(1 : ℝ) / (2 * Real.pi) < 0 := by
          apply div_neg_of_neg_of_pos <;> linarith
        nlinarith
      have e := Periodic.qParam_right_inv (h := 1) one_ne_zero hqPos2
      rw [← e]
      exact Periodic.differentiableAt_cuspFunction one_ne_zero hp (extendByZero_differentiableAt f hf hMapAux4)
  · intro u hu
    rw [ModularUnlikelyIntersections.expTwoPiI_eq_qParam, Periodic.eq_cuspFunction one_ne_zero hp, extendByZero_of_upper f hu]

end ModularUnlikelyIntersections.I
