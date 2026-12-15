/- Reading edition
Gives elementary estimates for grid cells, bounding |u − u0| by 2s from coordinate bounds
and showing equal floors of x/s and y/s force |x − y| < s.
-/

import Mathlib
import P.AdditionalResults.T.TaylorDominanceStatements
import P.AdditionalResults.R.RestrictionCoverCombinators

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.DiskCovering

open Metric

theorem norm_sub_lt_of_re_im {u u0 : ℂ} {s : ℝ} (hReLt3 : |u.re - u0.re| < s)
    (hImLt2 : |u.im - u0.im| < s) : ‖u - u0‖ < 2 * s := by
  have h := Complex.norm_le_abs_re_add_abs_im (u - u0)
  simp only [Complex.sub_re, Complex.sub_im] at h
  linarith

theorem abs_sub_lt_of_floor_eq2 {x y s : ℝ} (hs : 0 < s) (h : ⌊x / s⌋ = ⌊y / s⌋) :
    |x - y| < s := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h1
  exact h1

end ModularUnlikelyIntersections.A.DiskCovering

namespace ModularUnlikelyIntersections.A

open Metric ModularUnlikelyIntersections.A.DiskCovering

theorem derivation_descent : ModularUnlikelyIntersections.A.hFamilyBound2 := by
  intro ι _ J _ c F U ζ h σ r η hh hσ hr hη hU hF hc
  set s := r * σ * h / 2 with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨S1, hS1, hIntervalBound3⟩ := exists_floor_finset s (-(2 * h)) (2 * h) hs0
  let f : ℂ → ℤ × ℤ := fun u => (⌊(u.re - ζ.re) / s⌋, ⌊(u.im - ζ.im) / s⌋)
  have hf : ∀ u ∈ U, f u ∈ S1 ×ˢ S1 := by
    intro u hu
    have hd : ‖u - ζ‖ < 2 * h := by simpa [dist_eq_norm] using hU hu
    have hReLt3 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm (u - ζ)) hd)
    have hImLt2 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_im_le_norm (u - ζ)) hd)
    simp only [Complex.sub_re, Complex.sub_im] at hReLt3 hImLt2
    exact Finset.mem_product.2 ⟨hIntervalBound3 _ hReLt3.1.le hReLt3.2.le, hIntervalBound3 _ hImLt2.1.le hImLt2.2.le⟩
  have hcard : ((S1 ×ˢ S1).card : ℝ) ≤ (8 / (r * σ) + 2) ^ 2 := by
    have e : max (2 * h - -(2 * h)) 0 / s = 8 / (r * σ) := by
      rw [max_eq_left (by linarith), hs]
      field_simp
      ring
    rw [e] at hS1
    rw [Finset.card_product, Nat.cast_mul, sq]
    exact mul_le_mul hS1 hS1 (Nat.cast_nonneg _) (by positivity)
  have key := restricts_of_fiberwise c r η U f (S1 ×ˢ S1) _ 1 hf hcard zero_le_one ?_
  · simpa using key
  intro l _
  apply restricts_one_of_piece
  rcases Set.eq_empty_or_nonempty {u | u ∈ U ∧ f u = l} with he | ⟨u0, hInput7, hPairEq4⟩
  · right
    rw [he]
    exact Set.subsingleton_empty
  left
  set k : ℂ := ((σ * h : ℝ) : ℂ) with hk
  have hkNe : k ≠ 0 := by
    rw [hk]
    exact_mod_cast (mul_pos hσ hh).ne'
  have hNorm : ‖k‖ = σ * h := by
    rw [hk, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hσ hh)]
  refine ⟨fun u => (u - u0) / k, fun a q => ((‖F a u0‖ : ℂ))⁻¹ • F a (u0 + k * q), ?_, ?_, ?_, ?_, ?_⟩
  · rintro u ⟨_, huf⟩
    have e := huf.trans hPairEq4.symm
    simp only [f, Prod.mk.injEq] at e
    have h1 := abs_sub_lt_of_floor_eq2 hs0 e.1
    have h2 := abs_sub_lt_of_floor_eq2 hs0 e.2
    simp only [sub_sub_sub_cancel_right] at h1 h2
    have h3 := norm_sub_lt_of_re_im h1 h2
    rw [norm_div, hNorm, div_le_iff₀ (mul_pos hσ hh)]
    nlinarith
  · intro a
    have hmaps : Set.MapsTo (fun q : ℂ => u0 + k * q) (ball 0 1) (ball u0 (σ * h)) := by
      intro q hq
      rw [mem_ball, dist_eq_norm] at hq ⊢
      rw [add_sub_cancel_left, norm_mul, hNorm]
      simp only [sub_zero] at hq
      nlinarith [mul_pos hσ hh, norm_nonneg q]
    have hd : DifferentiableOn ℂ (fun q : ℂ => u0 + k * q) (ball 0 1) :=
      ((differentiable_const u0).add ((differentiable_const k).mul differentiable_id)).differentiableOn
    exact DifferentiableOn.const_smul ((hF u0 hInput7 a).1.comp hd hmaps) ((‖F a u0‖ : ℂ))⁻¹
  · intro a q hq
    have hq' : u0 + k * q ∈ ball u0 (σ * h) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hNorm]
      rw [mem_ball, dist_eq_norm, sub_zero] at hq
      nlinarith [mul_pos hσ hh, norm_nonneg q]
    have hF0 : 0 < ‖F a u0‖ := norm_pos_iff.2 (hF u0 hInput7 a).2.1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF0,
      inv_mul_le_iff₀ hF0]
    linarith [(hF u0 hInput7 a).2.2 _ hq']
  · intro a
    have hF0 : 0 < ‖F a u0‖ := norm_pos_iff.2 (hF u0 hInput7 a).2.1
    beta_reduce
    rw [mul_zero, add_zero, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hF0, inv_mul_cancel₀ hF0.ne']
  · rintro u ⟨hu2, _⟩ a
    obtain ⟨lam, hLam⟩ := hc u hu2 u0 hInput7 a
    have hF0 : 0 < ‖F a u0‖ := norm_pos_iff.2 (hF u0 hInput7 a).2.1
    refine ⟨((‖F a u0‖ : ℂ))⁻¹ * lam, ?_⟩
    have e : u0 + k * ((u - u0) / k) = u := by
      field_simp
      ring
    beta_reduce
    rw [e, mul_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hF0, inv_mul_le_iff₀ hF0]
    linarith

end ModularUnlikelyIntersections.A
