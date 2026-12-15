/- Reading edition
Uses uniqueness on overlapping right half-planes to glue holomorphic extensions agreeing
with a given function on Re w > 1 into one on Re w > ½.
-/

module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

namespace ZeroEstimates

open Complex Filter Topology Set

theorem isOpen_right_half_plane (a : ℝ) : IsOpen {w : ℂ | a < w.re} :=
  isOpen_lt continuous_const continuous_re

theorem eqOn_half_plane_of_eq_re_gt_one {f g : ℂ → ℂ} {a : ℝ} (ha : a < 1)
    (hf : DifferentiableOn ℂ f {w : ℂ | a < w.re}) (hg : DifferentiableOn ℂ g {w : ℂ | a < w.re})
    (hfg : ∀ w : ℂ, 1 < w.re → f w = g w) : EqOn f g {w : ℂ | a < w.re} := by
  have h2 : (2 : ℂ) ∈ {w : ℂ | a < w.re} := by
    simp only [mem_ofPred_eq, re_ofNat]
    linarith
  refine (hf.analyticOnNhd (isOpen_right_half_plane a)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (isOpen_right_half_plane a)) (convex_halfSpace_re_gt a).isPreconnected h2 ?_
  filter_upwards [(isOpen_right_half_plane 1).mem_nhds (by simp : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})]
    with w hw using hfg w hw

theorem half_plane_extension_delta_bounds {w : ℂ} (hw : 1 / 2 < w.re) :
    0 < max (1 / 4 : ℝ) (3 / 4 - w.re / 2) ∧ max (1 / 4 : ℝ) (3 / 4 - w.re / 2) < 1 / 2 ∧
      1 - max (1 / 4 : ℝ) (3 / 4 - w.re / 2) < w.re := by
  refine ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith), ?_⟩
  have := le_max_right (1 / 4 : ℝ) (3 / 4 - w.re / 2)
  linarith

theorem exists_extension_re_gt_half {F : ℂ → ℂ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w := by
  choose! G hHolo2 hEqAt using h
  set d : ℂ → ℝ := fun w => max (1 / 4 : ℝ) (3 / 4 - w.re / 2) with hd
  have hDeltaPairEstimate : ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ < 1 / 2 → 0 < δ₂ → δ₂ < 1 / 2 →
      EqOn (G δ₁) (G δ₂) {w : ℂ | 1 - min δ₁ δ₂ < w.re} := by
    intro δ₁ δ₂ h₁ h₁' h₂ h₂'
    refine eqOn_half_plane_of_eq_re_gt_one (by linarith [lt_min h₁ h₂])
      ((hHolo2 δ₁ h₁ h₁').mono fun w hw => ?_) ((hHolo2 δ₂ h₂ h₂').mono fun w hw => ?_)
      fun w hw => (hEqAt δ₁ h₁ h₁' w hw).trans (hEqAt δ₂ h₂ h₂' w hw).symm
    · simp only [mem_ofPred_eq] at hw ⊢
      linarith [min_le_left δ₁ δ₂]
    · simp only [mem_ofPred_eq] at hw ⊢
      linarith [min_le_right δ₁ δ₂]
  refine ⟨fun w => G (d w) w, fun w₀ hw₀ => ?_, fun w hw => ?_⟩
  · have hHalfLtReWZero : 1 / 2 < w₀.re := hw₀
    obtain ⟨h0, h1, h2⟩ := half_plane_extension_delta_bounds hHalfLtReWZero
    have hopen : IsOpen ({w : ℂ | 1 - d w₀ < w.re} ∩ {w : ℂ | 1 / 2 < w.re}) :=
      (isOpen_right_half_plane _).inter (isOpen_right_half_plane _)
    have hmem : w₀ ∈ {w : ℂ | 1 - d w₀ < w.re} ∩ {w : ℂ | 1 / 2 < w.re} := ⟨h2, hHalfLtReWZero⟩
    have heq : (fun w => G (d w) w) =ᶠ[𝓝 w₀] G (d w₀) := by
      filter_upwards [hopen.mem_nhds hmem] with w ⟨hw1, hwIn⟩
      obtain ⟨hAnalytic24, hEqOn4, hWeightAux⟩ := half_plane_extension_delta_bounds hwIn
      refine hDeltaPairEstimate (d w) (d w₀) hAnalytic24 hEqOn4 h0 h1 ?_
      simp only [mem_ofPred_eq]
      rcases min_choice (d w) (d w₀) with hm | hm <;> rw [hm]
      · exact hWeightAux
      · exact hw1
    have hda : DifferentiableAt ℂ (G (d w₀)) w₀ :=
      (hHolo2 (d w₀) h0 h1).differentiableAt ((isOpen_right_half_plane _).mem_nhds h2)
    exact (heq.differentiableAt_iff.2 hda).differentiableWithinAt
  · have hw' : 1 / 2 < w.re := by linarith
    obtain ⟨hAnalytic24, hEqOn4, -⟩ := half_plane_extension_delta_bounds hw'
    exact hEqAt (d w) hAnalytic24 hEqOn4 w hw

end ZeroEstimates
