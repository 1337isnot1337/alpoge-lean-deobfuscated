/- Reading edition
Constructs explicit preimages of nonzero complex numbers under u ↦ e^{2πiu} in a
unit-width strip and builds bounded holomorphic sector pieces from germs shifted to large
heights.
-/

import Mathlib
import P.AdditionalResults.Q.QExpansionBranchAnalysis
import P.AdditionalResults.S.SpecializingBivariatePolynomials
import P.AdditionalResults.G.GermRatiosAsJValues

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P.SectorCovers

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

noncomputable section

theorem expTwoPiI_add_I_mul_real (u : ℂ) (y : ℝ) :
    expTwoPiI (u + Complex.I * y) = (Real.exp (-2 * Real.pi * y) : ℂ) * expTwoPiI u := by
  unfold expTwoPiI
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * (y : ℂ)) * Complex.I_mul_I

theorem exists_exp_decay_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → Real.exp (-2 * Real.pi * y) < ε := by
  obtain ⟨Y, hYBound, hY⟩ := exists_im_bound_norm_expTwoPiI_lt hε
  refine ⟨Y, hYBound, fun y hy => ?_⟩
  have h := hY (Complex.I * y) (by simpa using hy)
  rwa [norm_expTwoPiI2, show (Complex.I * (y : ℂ)).im = y by simp] at h

theorem expTwoPiI_arg_log_preimage (q : ℂ) (hq : q ≠ 0) (c : ℕ) :
    expTwoPiI (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) = q := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hLogPolar : Complex.log q = (Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have key : 2 * (Real.pi : ℂ) * Complex.I * (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.log q + (c : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hLogPolar]
    push_cast
    field_simp
    linear_combination (-(Real.log ‖q‖ : ℂ)) * Complex.I_mul_I
  unfold expTwoPiI
  rw [key, Complex.exp_add, Complex.exp_log hq, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem exists_expTwoPiI_preimage_strip {q : ℂ} (hq : q ≠ 0) :
    ∃ u : ℂ, expTwoPiI u = q ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ u.im = -Real.log ‖q‖ / (2 * Real.pi) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h1 := Complex.neg_pi_lt_arg q
  have h2 := Complex.arg_le_pi q
  by_cases ha : q.arg < 0
  · refine ⟨_, expTwoPiI_arg_log_preimage q hq 1, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : -(1 / 2 : ℝ) < q.arg / (2 * Real.pi) := by
        rw [lt_div_iff₀ hπ]; linarith
      linarith
    · have : q.arg / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos ha hπ
      linarith
    · ring
  · refine ⟨_, expTwoPiI_arg_log_preimage q hq 0, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : 0 ≤ q.arg / (2 * Real.pi) := div_nonneg (not_lt.mp ha) hπ.le
      linarith
    · have : q.arg / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ hπ]; linarith
      linarith
    · ring

theorem powSubst_ne_zero (e : ℕ+) {f : analyticGerms} (hf : f ≠ 0) : powSubst e f ≠ 0 := by
  intro h
  obtain ⟨g, hg, hfg, -⟩ := GermReparam.exists_representative f
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), germRepresentative f (s ^ (e : ℕ)) = 0 := by
    have h0 := GermReparam.rep_powSubst e f
    rw [h] at h0
    filter_upwards [h0.symm.trans rep_zero] with s hs using hs
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g (s ^ (e : ℕ)) = 0 := by
    filter_upwards [h1, (GermReparam.tendsto_pow_nhds_zero_of_ne e (PNat.ne_zero e)).eventually hfg] with s h1 h2
    rw [← h2]
    exact h1
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h3 | h3
  · exact hf (GermReparam.eq_zero_of_rep_eventually_zero f (hfg.trans h3))
  · have h4 := (GermReparam.tendsto_pow_punctured e (PNat.ne_zero e)).eventually h3
    obtain ⟨s, hs1, hSWithin⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h4).exists
    exact hSWithin hs1

theorem exists_uniform_norm_and_im_bounds {n : ℕ} (φ : Fin n → ℂ → ℂ)
    (hB : ∀ k, ∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B)
    (hY : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (φ k q).im) :
    ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im := by
  classical
  choose boundFn4 hkMul using hB
  choose complexMatrixEmbedding hckAux hHeightBound using hY
  obtain ⟨B, hB⟩ := exists_upper_bound_finset Finset.univ boundFn4
  let s : Finset ℝ := insert 1 (Finset.univ.image complexMatrixEmbedding)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨B, s.min' hs, ?_, fun k q hq =>
    ⟨(hkMul k q hq).trans (hB k (Finset.mem_univ _)), ?_⟩⟩
  · rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      rw [← hk]
      exact hckAux k
  · exact (s.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).trans (hHeightBound k q hq)

def sectorPieceOfBounds {n : ℕ} (e : Fin n → ℕ) (φ : Fin n → ℂ → ℂ)
    (hd : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1))
    (hb : ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im) :
    UpperHalfPlaneParametrization n where
  e := e
  φ := φ
  B := Classical.choose hb
  hyPos := Classical.choose (Classical.choose_spec hb)
  diff := hd
  bound := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).1
  hBoundPos := (Classical.choose_spec (Classical.choose_spec hb)).1
  hBoundSpec := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).2

theorem exists_height_shifted_germ_bounds (φ : analyticGerms) (e' : ℕ) (h : 0 < e' ∨ 0 < (ev φ).im) :
    ∃ yBound2 : ℝ, ∀ theta_mem_projective_cone : ℝ, yBound2 ≤ theta_mem_projective_cone →
      DifferentiableOn ℂ (fun q => (e' : ℂ) * (Complex.I * theta_mem_projective_cone) +
        germRepresentative φ ((Real.exp (-2 * Real.pi * theta_mem_projective_cone) : ℂ) * q)) (ball 0 1) ∧
      (∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(e' : ℂ) * (Complex.I * theta_mem_projective_cone) +
        germRepresentative φ ((Real.exp (-2 * Real.pi * theta_mem_projective_cone) : ℂ) * q)‖ ≤ B) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((e' : ℂ) * (Complex.I * theta_mem_projective_cone) +
        germRepresentative φ ((Real.exp (-2 * Real.pi * theta_mem_projective_cone) : ℂ) * q)).im := by
  obtain ⟨g, hg, hfg, -⟩ := GermReparam.exists_representative φ
  set valueAtZero := germRepresentative φ 0 with hBaseEq5
  have hw0 : valueAtZero = ev φ := (GermReparam.ev_eq_rep_zero φ).symm
  set δ : ℝ := if e' = 0 then valueAtZero.im / 2 else 1 with hδ
  have hDeltaPos3 : 0 < δ := by
    simp only [hδ]
    split_ifs with he
    · rcases h with h | h
      · omega
      · rw [hw0]
        linarith
    · exact one_pos
  have hdiff : ∀ᶠ x in 𝓝 (0 : ℂ), DifferentiableAt ℂ (germRepresentative φ) x := by
    filter_upwards [hfg.eventuallyEq_nhds, hg.eventually_analyticAt] with x h1 h2
    exact h2.differentiableAt.congr_of_eventuallyEq h1
  have hcont : ∀ᶠ x in 𝓝 (0 : ℂ), ‖germRepresentative φ x - valueAtZero‖ < δ := by
    have hc0 : ContinuousAt (germRepresentative φ) 0 := hdiff.self_of_nhds.continuousAt
    filter_upwards [hc0.eventually (Metric.ball_mem_nhds valueAtZero hDeltaPos3)] with x hx
    rwa [dist_eq_norm] at hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hdiff.and hcont)
  obtain ⟨hSmallRadius, -, hExpSmall⟩ := exists_exp_decay_threshold (lt_min hr one_pos)
  refine ⟨max hSmallRadius (|valueAtZero.im| + 2), fun theta_mem_projective_cone hy1 => ?_⟩
  set rho := Real.exp (-2 * Real.pi * theta_mem_projective_cone) with hRhoDef5
  have hRhoLtMin : rho < min r 1 := hExpSmall theta_mem_projective_cone (le_trans (le_max_left _ _) hy1)
  have hRhoPos : 0 < rho := Real.exp_pos _
  have hmem : ∀ q ∈ ball (0 : ℂ) 1, dist ((rho : ℂ) * q) 0 < r := by
    intro q hq
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRhoPos]
    rw [mem_ball, dist_zero_right] at hq
    have : rho * ‖q‖ ≤ rho * 1 := mul_le_mul_of_nonneg_left hq.le hRhoPos.le
    linarith [min_le_left r 1]
  refine ⟨?_, ⟨‖(e' : ℂ) * (Complex.I * theta_mem_projective_cone)‖ + ‖valueAtZero‖ + δ, fun q hq => ?_⟩, ⟨δ, hDeltaPos3, fun q hq => ?_⟩⟩
  · intro q hq
    have h1 := (hball (hmem q hq)).1
    exact ((differentiableAt_const _).add
      (h1.comp q (differentiableAt_id.const_mul _))).differentiableWithinAt
  · have h2 := (hball (hmem q hq)).2
    have h3 : ‖germRepresentative φ ((rho : ℂ) * q)‖ ≤ ‖valueAtZero‖ + ‖germRepresentative φ ((rho : ℂ) * q) - valueAtZero‖ := norm_le_insert' _ _
    calc ‖(e' : ℂ) * (Complex.I * theta_mem_projective_cone) + germRepresentative φ ((rho : ℂ) * q)‖
        ≤ ‖(e' : ℂ) * (Complex.I * theta_mem_projective_cone)‖ + ‖germRepresentative φ ((rho : ℂ) * q)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · have h2 := (hball (hmem q hq)).2
    have h3 : |(germRepresentative φ ((rho : ℂ) * q) - valueAtZero).im| ≤ ‖germRepresentative φ ((rho : ℂ) * q) - valueAtZero‖ :=
      Complex.abs_im_le_norm _
    have hImagPart : ((e' : ℂ) * (Complex.I * theta_mem_projective_cone) + germRepresentative φ ((rho : ℂ) * q)).im =
        e' * theta_mem_projective_cone + (germRepresentative φ ((rho : ℂ) * q)).im := by simp
    rw [hImagPart]
    have h4 : valueAtZero.im - δ ≤ (germRepresentative φ ((rho : ℂ) * q)).im := by
      have h5 := neg_abs_le (germRepresentative φ ((rho : ℂ) * q) - valueAtZero).im
      rw [Complex.sub_im] at h5 h3
      linarith
    by_cases he : e' = 0
    · have hDeltaEq14 : δ = valueAtZero.im / 2 := by simp only [hδ, if_pos he]
      rw [hDeltaEq14] at h4 ⊢
      rw [he]
      simp only [Nat.cast_zero, zero_mul,      zero_add]
      linarith
    · have hDeltaEq14 : δ = 1 := by simp only [hδ, if_neg he]
      rw [hDeltaEq14] at h4 ⊢
      have he1 : (1 : ℝ) ≤ e'     := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
      have hy : |valueAtZero.im| + 2 ≤ theta_mem_projective_cone := le_trans (le_max_right _ _) hy1
      have hy0 : 0 ≤ theta_mem_projective_cone := by linarith [abs_nonneg valueAtZero.im]
      nlinarith [neg_abs_le valueAtZero.im, mul_le_mul_of_nonneg_right he1 hy0]

end

end ModularUnlikelyIntersections.P.SectorCovers
