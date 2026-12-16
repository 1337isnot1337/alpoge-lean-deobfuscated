/- Reading edition
Proves the local sector-cover property near an interior point z0 using root extraction,
small-norm power estimates, analyticity of j near z0, and genericity of its translated
germ.
-/

import Mathlib
import P.AdditionalResults.J.JFiberSectorTransport

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P.SectorCovers

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem exists_small_root {t : ℂ} (ht : t ≠ 0) {M : ℕ} (hM : M ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (htc : ‖t‖ < c ^ M) : ∃ s : ℂ, s ^ M = t ∧ s ≠ 0 ∧ ‖s‖ < c := by
  refine ⟨t ^ ((M : ℂ)⁻¹), Complex.cpow_nat_inv_pow t hM, ?_, ?_⟩
  · intro h
    apply ht
    rw [← Complex.cpow_nat_inv_pow t hM, h, zero_pow hM]
  · by_contra h
    push_neg at h
    have h2 := pow_le_pow_left₀ hc h M
    rw [← norm_pow, Complex.cpow_nat_inv_pow t hM] at h2
    linarith

theorem exists_scaled_exp_pow_preimage {radius16 : ℝ} (hρ : 0 < radius16) {M : ℕ} (hM : M ≠ 0) (Y : ℝ) {t : ℂ} (ht : t ≠ 0)
    (htc : ‖t‖ < (radius16 * Real.exp (-2 * Real.pi * Y)) ^ M) :
    ∃ u : ℂ, ((radius16 : ℂ) * expTwoPiI u) ^ M = t ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ Y < u.im := by
  obtain ⟨s, hs, hs0, hSSpec⟩ := exists_small_root ht hM (by positivity) htc
  have hRhoCastNeZero : (radius16 : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hq : s / radius16 ≠ 0 := div_ne_zero hs0 hRhoCastNeZero
  obtain ⟨u, hu, hReal2, hImBound3, hMapAux4⟩ := exists_expTwoPiI_preimage_strip hq
  refine ⟨u, ?_, hReal2, hImBound3, ?_⟩
  · rw [hu, mul_div_cancel₀ _ hRhoCastNeZero, hs]
  · rw [hMapAux4]
    have h1 : ‖s / radius16‖ < Real.exp (-2 * Real.pi * Y) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_iff₀ hρ, mul_comm]
      exact hSSpec
    have h2 : Real.log ‖s / radius16‖ < -2 * Real.pi * Y := by
      rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hq)]
      exact h1
    rw [lt_div_iff₀ (by positivity)]
    linarith

theorem norm_scaled_pow_le {radius16 : ℝ} (h0 : 0 < radius16) (h1 : radius16 ≤ 1) {M : ℕ} (hM : M ≠ 0) {q : ℂ}
    (hq : ‖q‖ ≤ 1) : ‖((radius16 : ℂ) * q) ^ M‖ ≤ radius16 := by
  have hn : ‖(radius16 : ℂ) * q‖ ≤ radius16 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    calc radius16 * ‖q‖ ≤ radius16 * 1 := mul_le_mul_of_nonneg_left hq h0.le
      _ = radius16 := mul_one _
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (hn.trans h1) hM).trans hn

theorem analyticAt_j_translate {z0 : ℂ} (hZNe2 : z0 ∈ upperHalf) : AnalyticAt ℂ (fun t => jComplex (z0 + t)) 0 := by
  have h : AnalyticAt ℂ jComplex (z0 + 0) := by
    rw [add_zero]
    exact ModularUnlikelyIntersections.J.jInvariantProperties.1.1.analyticAt (ModularUnlikelyIntersections.A.AnalyticFoundations.is_open_upper_half_plane.mem_nhds hZNe2)
  exact h.comp (analyticAt_const.add analyticAt_id)

theorem ball_subset_upper_half_plane {z0 : ℂ} {r : ℝ} (hr : r ≤ z0.im) : ball z0 r ⊆ upperHalf := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have h := Complex.abs_im_le_norm (w - z0)
  rw [Complex.sub_im] at h
  show 0 < w.im
  linarith [neg_abs_le (w.im - z0.im)]

theorem isGenericPair_j_translate {z0 : ℂ} (hZNe2 : z0 ∈ upperHalf) :
    IsGenericPair (GermReparam.germOf (fun t => jComplex (z0 + t)) (analyticAt_j_translate hZNe2)) 1 := by
  intro p hp hPos
  have hfA := GermReparam.rep_germOf (fun t => jComplex (z0 + t)) (analyticAt_j_translate hZNe2)
  have hf1 : germRepresentative (1 : analyticGerms) =ᶠ[𝓝 0] 1 := rep_eventuallyEq_of_coe _ _ rfl
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval (jComplex (z0 + t)) = 0 := by
    filter_upwards [hPos, hfA, hf1] with t h1 h2 h3
    have h2' : germRepresentative (GermReparam.germOf (fun t => jComplex (z0 + t)) (analyticAt_j_translate hZNe2)) t =
      jComplex (z0 + t) := h2
    have hEvalOne2 : germRepresentative (1 : analyticGerms) t = 1 := h3
    rw [h2', hEvalOne2] at h1
    simpa using h1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h2
  have hr : 0 < min ε z0.im := lt_min hε hZNe2
  refine jInvariant_image_open_infinite ModularUnlikelyIntersections.J.jInvariantProperties isOpen_ball (ball_subset_upper_half_plane (min_le_right _ _))
    ⟨z0, mem_ball_self hr⟩ ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨w, hw, rfl⟩
  have h := hb (show dist (w - z0) 0 < ε by
    rw [dist_zero_right, ← dist_eq_norm]
    exact lt_of_lt_of_le hw (min_le_left _ _))
  rw [add_sub_cancel] at h
  exact h

theorem change_coordinates_one (w : ℂ) : mobius_action 1 w = w := by simp [mobius_action]

theorem local_sector_cover_holds (hInput32 : JFiberIsOrbit) : PuncturedNeighborhoodParametrization := by
  classical
  intro n V i hi z0 hZNe2
  have hJ1 := ModularUnlikelyIntersections.J.jInvariantProperties
  set A := GermReparam.germOf (fun t => jComplex (z0 + t)) (analyticAt_j_translate hZNe2) with hADef
  obtain ⟨M, heightThreshold, -, hLiftSpec⟩ := exists_upperHalfPlaneParametrization_cover_of_isGenericPair hInput32 V i hi A 1 (isGenericPair_j_translate hZNe2)
  have hMNeZero : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hfA := GermReparam.rep_germOf (fun t => jComplex (z0 + t)) (analyticAt_j_translate hZNe2)
  have hf1 : germRepresentative (1 : analyticGerms) =ᶠ[𝓝 0] 1 := rep_eventuallyEq_of_coe _ _ rfl
  obtain ⟨ballRadius, hBallRadiusPos, hb1⟩ := Metric.eventually_nhds_iff.mp (hfA.and hf1)
  obtain ⟨expThreshold, -, hExpSmall⟩ := exists_exp_decay_threshold (lt_min one_pos (half_pos hZNe2))
  set maxHeight := max heightThreshold expThreshold with hYMax
  set radius16 := Real.exp (-2 * Real.pi * maxHeight) with hRhoDef5
  have hRhoLtMin : radius16 < min 1 (z0.im / 2) := hExpSmall maxHeight (le_max_right _ _)
  have hRhoPos : 0 < radius16 := Real.exp_pos _
  have hRhoLeOne2 : radius16 ≤ 1 := (lt_of_lt_of_le hRhoLtMin (min_le_left _ _)).le
  have hRhoLtHalfIm : radius16 < z0.im / 2 := lt_of_lt_of_le hRhoLtMin (min_le_right _ _)
  set powerChart : ℂ → ℂ := fun q => z0 + ((radius16 : ℂ) * q) ^ (M : ℕ) with hShift11
  have hPowerChartDiff : DifferentiableOn ℂ powerChart (ball 0 1) :=
    ((differentiable_const _).add (((differentiable_const _).mul differentiable_id).pow _)).differentiableOn
  have hNormPowLeRho : ∀ q ∈ ball (0 : ℂ) 1, ‖((radius16 : ℂ) * q) ^ (M : ℕ)‖ ≤ radius16 := fun q hq =>
    norm_scaled_pow_le hRhoPos hRhoLeOne2 hMNeZero (by rw [mem_ball, dist_zero_right] at hq; exact hq.le)
  obtain ⟨branches, hBranchSpec, hBranchCover⟩ := hLiftSpec maxHeight (le_max_left _ _) 0 powerChart hPowerChartDiff
    ⟨‖z0‖ + 1, fun q hq => (norm_add_le _ _).trans (by linarith [hNormPowLeRho q hq])⟩
    ⟨z0.im / 2, half_pos hZNe2, fun q hq => by
      have h1 := Complex.abs_im_le_norm (((radius16 : ℂ) * q) ^ (M : ℕ))
      have h2 := neg_abs_le (((radius16 : ℂ) * q) ^ (M : ℕ)).im
      simp only [hShift11, Complex.add_im]
      linarith [hNormPowLeRho q hq]⟩
  obtain ⟨heightBound, hHeightBound⟩ := exists_im_bound_zero_locus_persists hJ1 branches V.G
  set minHeight := max heightBound 1 with hAuxDef
  set ρ := min ballRadius ((radius16 * Real.exp (-2 * Real.pi * minHeight)) ^ (M : ℕ)) with hRhoDef
  have hRadiusPos : 0 < ρ := lt_min hBallRadiusPos (by positivity)
  have hRadiusLePow : ρ ≤ (radius16 * Real.exp (-2 * Real.pi * minHeight)) ^ (M : ℕ) := min_le_right _ _
  have hBranchCoord : ∀ β ∈ branches, ∀ u : ℂ, β.β u i = z0 + ((radius16 : ℂ) * expTwoPiI u) ^ (M : ℕ) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := hBranchSpec β hβ
    simp [UpperHalfPlaneParametrization.β, he, hφ, hShift11]
  have hBranchCoordSurj : ∀ β ∈ branches, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ upperHalf, β.β u i = w := by
    intro β hβ w hw0 hw
    obtain ⟨u, hu, -, -, hMapAux4⟩ := exists_scaled_exp_pow_preimage hRhoPos hMNeZero minHeight (norm_pos_iff.mp hw0) (lt_of_lt_of_le hw hRadiusLePow)
    refine ⟨u, show 0 < u.im by linarith [le_max_right heightBound 1], ?_⟩
    rw [hBranchCoord β hβ u, hu]
    ring
  have hBranchOver : ∀ β ∈ branches, ∀ u : ℂ, minHeight ≤ u.im → jMap (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine over_of_const_coords_infinite_image V β i (fun k hk => ?_) ?_ (hHeightBound β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := hBranchSpec β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [UpperHalfPlaneParametrization.β, he, hw]⟩
    · let U : Set ℂ := ball z0 ρ ∩ {z0}ᶜ
      have hUo : IsOpen U := isOpen_ball.inter isOpen_compl_singleton
      have hUSubsetDomain : U ⊆ upperHalf := fun w hw => ball_subset_upper_half_plane (r := ρ) (by
        have h1 : (radius16 * Real.exp (-2 * Real.pi * minHeight)) ^ (M : ℕ) ≤ radius16 * Real.exp (-2 * Real.pi * minHeight) :=
          pow_le_of_le_one (by positivity) (by
            have : Real.exp (-2 * Real.pi * minHeight) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              nlinarith [Real.pi_pos, le_max_right heightBound 1]
            nlinarith) hMNeZero
        have h2 : radius16 * Real.exp (-2 * Real.pi * minHeight) ≤ radius16 := by
          have : Real.exp (-2 * Real.pi * minHeight) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [Real.pi_pos, le_max_right heightBound 1]
          nlinarith
        linarith) hw.1
      have hUne : U.Nonempty := by
        refine ⟨z0 + ((ρ / 2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (half_pos hRadiusPos)]
          linarith
        · intro h
          have h' : ((ρ / 2 : ℝ) : ℂ) = 0 := by
            have := congrArg (fun x => x - z0) (Set.mem_singleton_iff.mp h)
            simpa using this
          have : ρ / 2 = 0 := by exact_mod_cast h'
          linarith
      refine (jInvariant_image_open_infinite hJ1 hUo hUSubsetDomain hUne).mono (Set.image_mono ?_)
      intro w hw
      have hw1 : ‖w - z0‖ < ρ := by rw [← dist_eq_norm]; exact hw.1
      have hw0 : 0 < ‖w - z0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.2)
      obtain ⟨u, hu, hBranchCoordEq⟩ := hBranchCoordSurj β hβ w hw0 hw1
      exact ⟨u, hu, hBranchCoordEq⟩
  refine ⟨ρ, hRadiusPos, ↑(branches.filter (fun β => Over β V)), Finset.finite_toSet _,
    fun β hβ => (Finset.mem_filter.mp hβ).2, ?_, fun β hβ => hBranchCoordSurj β (Finset.mem_filter.mp hβ).1⟩
  intro z hz hV hCoordNe hzi
  obtain ⟨u, hu, hReal2, hImBound3, hMapAux4⟩ :=
    exists_scaled_exp_pow_preimage hRhoPos hMNeZero minHeight (norm_pos_iff.mp hCoordNe) (lt_of_lt_of_le hzi hRadiusLePow)
  have hUMemR : u ∈ R := ⟨hReal2, hImBound3, by linarith [le_max_right heightBound 1]⟩
  have hu0 : 0 < u.im := by linarith [le_max_right heightBound 1]
  have hq : expTwoPiI (u + Complex.I * maxHeight) ^ (M : ℕ) = z i - z0 := by rw [expTwoPiI_add_I_mul_real, ← hRhoDef5, hu]
  have ht : dist (z i - z0) 0 < ballRadius := by
    rw [dist_zero_right]
    exact lt_of_lt_of_le hzi (min_le_left _ _)
  obtain ⟨hA1, hB1⟩ := hb1 ht
  have hEvalA : germRepresentative A (z i - z0) = jComplex (z0 + (z i - z0)) := hA1
  have hEvalOne : germRepresentative (1 : analyticGerms) (z i - z0) = 1 := hB1
  obtain ⟨β, hβ, hg⟩ := hBranchCover z hz hV u hu0 (by rw [hq, hEvalOne]; exact one_ne_zero)
    (by rw [hq, hEvalA, hEvalOne, div_one, add_sub_cancel])
  choose g hg' using hg
  let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then 1 else g k h
  have hZEqAction : z = act2 γ (β.β u) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [act2, γ, dif_pos rfl, change_coordinates_one]
      rw [hBranchCoord β hβ u, hu]
      ring
    · simp only [act2, γ, dif_neg hk]
      exact hg' k hk
  have hBranchImageMem : jMap (β.β u) ∈ V.V := by
    rw [← jMap_arithmeticAction hJ1 γ (fun k => sector_mem_upper β hu0 k), ← hZEqAction]
    exact hV
  refine ⟨β, Finset.mem_filter.mpr ⟨hβ, hBranchOver β hβ u hMapAux4.le hBranchImageMem⟩, u, hUMemR, γ, by simp [γ], hZEqAction⟩

end

end ModularUnlikelyIntersections.P.SectorCovers
