/- Reading edition
Proves integer-translation invariance of e^{2πiu}, the action of powers of T, and a
rescaling identity, then derives a finite sector cover from the statement that j-fibres
are SL2(ℤ)-orbits.
-/

import Mathlib
import P.AdditionalResults.L.LocalSectorCoverNearInteriorPoint

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P.SectorCovers

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem expTwoPiI_sub_int (x : ℂ) (k : ℤ) : expTwoPiI (x - k) = expTwoPiI x := by
  unfold expTwoPiI
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x - k) =
      2 * Real.pi * Complex.I * x + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem changeCoordinates_T_zpow (k : ℤ) {w : ℂ} (hw : w ∈ upperHalf) : mobius_action (ModularGroup.T ^ k) w = w + k := by
  have h := changeCoordinates_eq_smul (ModularGroup.T ^ k) ⟨w, hw⟩
  rw [ModularGroup.coe_T_zpow_smul_eq] at h
  exact h

theorem rescale_strip_point_identity (M : ℕ+) (theta_mem_projective_cone : ℝ) (w : ℂ) (a : ℝ) (ha : a * M = w.re) :
    (M : ℂ) * (((a : ℝ) : ℂ) + Complex.I * ((w.im / M - theta_mem_projective_cone : ℝ) : ℂ)) +
      Complex.I * ((M : ℂ) * theta_mem_projective_cone) = w := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast PNat.ne_zero M
  apply Complex.ext
  · simp
    linarith [mul_comm a (M : ℝ)]
  · simp
    field_simp
    ring

theorem deltaRatio_germ_nonalgebraic : IsGenericPair 1 (GermReparam.germOf discriminantRatioCuspFunction ModularUnlikelyIntersections.J.jInvariantProperties.2.2.2.1) := by
  intro p hp hPolyCondition
  have hJ1 := ModularUnlikelyIntersections.J.jInvariantProperties
  obtain ⟨approxPoint, C, hJProp5⟩ := hJ1.2.2.2.2.2
  have hfB := GermReparam.rep_germOf discriminantRatioCuspFunction hJ1.2.2.2.1
  have hf1 : germRepresentative (1 : analyticGerms) =ᶠ[𝓝 0] 1 := rep_eventuallyEq_of_coe _ _ rfl
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp (hPolyCondition.and (hfB.and hf1))
  obtain ⟨yMin, hThresholdBound, hEpsBound4⟩ := exists_im_bound_norm_expTwoPiI_lt hε
  set Y' := max (max yMin approxPoint) 0 with hY'
  have hEvalZeroAbove : ∀ z : ℂ, Y' < z.im → p.eval (jComplex z) = 0 := by
    intro z hz
    have h1 : yMin ≤ z.im := by linarith [le_max_left yMin approxPoint, le_max_left (max yMin approxPoint) 0]
    have h2 : approxPoint ≤ z.im := by linarith [le_max_right yMin approxPoint, le_max_left (max yMin approxPoint) 0]
    obtain ⟨hn, hB, hEvalRelation⟩ := hb (show dist (expTwoPiI z) 0 < ε by rw [dist_zero_right]; exact hEpsBound4 z h1)
    have hB' : germRepresentative (GermReparam.germOf discriminantRatioCuspFunction hJ1.2.2.2.1) (expTwoPiI z) = discriminantRatioCuspFunction (expTwoPiI z) := hB
    have hEvalOne2 : germRepresentative (1 : analyticGerms) (expTwoPiI z) = 1 := hEvalRelation
    have hj := (hJProp5 z h2).1
    have hNonzero : discriminantRatioCuspFunction (expTwoPiI z) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    have hn2 : ¬(germRepresentative (GermReparam.germOf discriminantRatioCuspFunction hJ1.2.2.2.1) (expTwoPiI z) ≠ 0 ∧
        p.eval (germRepresentative (1 : analyticGerms) (expTwoPiI z) / germRepresentative (GermReparam.germOf discriminantRatioCuspFunction hJ1.2.2.2.1) (expTwoPiI z)) ≠ 0) := hn
    rw [hB', hEvalOne2] at hn2
    have hReciprocalEq : 1 / discriminantRatioCuspFunction (expTwoPiI z) = jComplex z := by
      rw [one_div]
      exact (eq_inv_of_mul_eq_one_left hj).symm
    rw [hReciprocalEq] at hn2
    by_contra hc
    exact hn2 ⟨hNonzero, hc⟩
  have hUo : IsOpen {z : ℂ | Y' < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hSubsetUpper : {z : ℂ | Y' < z.im} ⊆ upperHalf := fun z hz => by
    show 0 < z.im
    have : (0 : ℝ) ≤ Y' := le_max_right _ _
    exact lt_of_le_of_lt this hz
  have hUne : ({z : ℂ | Y' < z.im}).Nonempty := ⟨Complex.I * ((Y' + 1 : ℝ) : ℂ), by simp⟩
  refine jInvariant_image_open_infinite hJ1 hUo hSubsetUpper hUne ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact hEvalZeroAbove z hz

theorem sector_cover_of_jFiber_orbits (hInput32 : JFiberIsOrbit) : CuspParametrization := by
  classical
  intro n V i hi
  have hJ1 := ModularUnlikelyIntersections.J.jInvariantProperties
  obtain ⟨approxPoint, C, hJProp5⟩ := hJ1.2.2.2.2.2
  set auxSeries := GermReparam.germOf discriminantRatioCuspFunction hJ1.2.2.2.1 with hAuxDef3
  obtain ⟨M, hMCondition, -, hKey⟩ := exists_upperHalfPlaneParametrization_cover_of_isGenericPair hInput32 V i hi 1 auxSeries deltaRatio_germ_nonalgebraic
  have hMCastNeZero : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hMr : (0 : ℝ) < M := by exact_mod_cast PNat.pos M
  have hfB := GermReparam.rep_germOf discriminantRatioCuspFunction hJ1.2.2.2.1
  have hf1 : germRepresentative (1 : analyticGerms) =ᶠ[𝓝 0] 1 := rep_eventuallyEq_of_coe _ _ rfl
  obtain ⟨radius, hRadiusPos, hb1⟩ := Metric.eventually_nhds_iff.mp (hfB.and hf1)
  obtain ⟨yMin, -, hEpsBound4⟩ := exists_im_bound_norm_expTwoPiI_lt hRadiusPos
  set theta_mem_projective_cone := max hMCondition 1 with hYMax
  have hOneLeY : 1 ≤ theta_mem_projective_cone := le_max_right _ _
  set constShift : ℂ → ℂ := fun _ => Complex.I * ((M : ℂ) * theta_mem_projective_cone) with hShift11
  have hImEq : ∀ q, (constShift q).im = M * theta_mem_projective_cone := fun q => by simp [hShift11]
  obtain ⟨betaSet, hBetaSetCondition, hBetaSetProperty⟩ := hKey theta_mem_projective_cone (le_max_left _ _) M constShift (differentiableOn_const _)
    ⟨‖Complex.I * ((M : ℂ) * theta_mem_projective_cone)‖, fun _ _ => le_rfl⟩
    ⟨M * theta_mem_projective_cone, by positivity, fun q _ => (hImEq q).ge⟩
  obtain ⟨heightBound, hHeightBound⟩ := exists_im_bound_zero_locus_persists hJ1 betaSet V.G
  set height := max heightBound 1 with hAuxDef
  have hOneLeW2 : 1 ≤ height := le_max_right _ _
  set Y := max (M * (height + theta_mem_projective_cone)) (max yMin approxPoint) with hYDef
  have hBetaCoordEq : ∀ β ∈ betaSet, ∀ u : ℂ, β.β u i = (M : ℂ) * u + Complex.I * ((M : ℂ) * theta_mem_projective_cone) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := hBetaSetCondition β hβ
    simp [UpperHalfPlaneParametrization.β, he, hφ, hShift11]
  have hBetaCoordSurj : ∀ β ∈ betaSet, ∀ w : ℂ, M * theta_mem_projective_cone < w.im → ∃ u ∈ upperHalf, β.β u i = w := by
    intro β hβ w hw
    refine ⟨((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - theta_mem_projective_cone : ℝ) : ℂ), ?_, ?_⟩
    · show 0 < (((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - theta_mem_projective_cone : ℝ) : ℂ)).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      rw [sub_pos, lt_div_iff₀ hMr]
      linarith
    · rw [hBetaCoordEq β hβ]
      exact rescale_strip_point_identity M theta_mem_projective_cone w _ (by field_simp)
  have hBranchOver : ∀ β ∈ betaSet, ∀ u : ℂ, height ≤ u.im → jMap (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine over_of_const_coords_infinite_image V β i (fun k hk => ?_) ?_ (hHeightBound β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := hBetaSetCondition β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [UpperHalfPlaneParametrization.β, he, hw]⟩
    · have hUo : IsOpen {w : ℂ | M * theta_mem_projective_cone < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have hSubsetUpper : {w : ℂ | M * theta_mem_projective_cone < w.im} ⊆ upperHalf := fun w hw => by
        show 0 < w.im
        have : (0 : ℝ) ≤ M * theta_mem_projective_cone := by positivity
        exact lt_of_le_of_lt this hw
      have hUne : ({w : ℂ | M * theta_mem_projective_cone < w.im}).Nonempty :=
        ⟨Complex.I * ((M * theta_mem_projective_cone + 1 : ℝ) : ℂ), by simp⟩
      refine (jInvariant_image_open_infinite hJ1 hUo hSubsetUpper hUne).mono (Set.image_mono ?_)
      intro w hw
      obtain ⟨u, hu, hBetaCoordEqW⟩ := hBetaCoordSurj β hβ w hw
      exact ⟨u, hu, hBetaCoordEqW⟩
  have hScaledHeightLeY : M * (height + theta_mem_projective_cone) ≤ Y := le_max_left _ _
  refine ⟨Y, ↑(betaSet.filter (fun β => Over β V)), Finset.finite_toSet _, fun β hβ => ?_, ?_,
    fun β hβ w hw => hBetaCoordSurj β (Finset.mem_filter.mp hβ).1 w ?_⟩
  · obtain ⟨hBetaMem, hO⟩ := Finset.mem_filter.mp hβ
    refine ⟨hO, ?_⟩
    rw [(hBetaSetCondition β hBetaMem).1]
    exact PNat.pos M
  · intro z hz hV hzi
    have hImGe2 : approxPoint ≤ (z i).im := by linarith [le_max_right yMin approxPoint, le_max_right (M * (height + theta_mem_projective_cone)) (max yMin approxPoint)]
    have hImGe1 : yMin ≤ (z i).im := by linarith [le_max_left yMin approxPoint, le_max_right (M * (height + theta_mem_projective_cone)) (max yMin approxPoint)]
    set x := (z i).re / M with hxDef
    set intShift : ℤ := ⌊x⌋ * ((M : ℕ) : ℤ) with hReEq3
    set u : ℂ := ((Int.fract x : ℝ) : ℂ) + Complex.I * (((z i).im / M - theta_mem_projective_cone : ℝ) : ℂ) with hUDef5
    have hfr : Int.fract x * M = (z i - intShift).re := by
      rw [Complex.sub_re, Complex.intCast_re, hReEq3]
      push_cast
      rw [← Int.self_sub_floor, hxDef]
      field_simp
    have hzu : (M : ℂ) * u + Complex.I * ((M : ℂ) * theta_mem_projective_cone) = z i - intShift := by
      have h := rescale_strip_point_identity M theta_mem_projective_cone (z i - intShift) (Int.fract x) hfr
      rw [Complex.sub_im, Complex.intCast_im, sub_zero] at h
      exact h
    have hUIm : u.im = (z i).im / M - theta_mem_projective_cone := by simp [hUDef5]
    have hLowerLeImU : height ≤ u.im := by
      rw [hUIm, le_sub_iff_add_le, le_div_iff₀ hMr]
      linarith
    have hu0 : 0 < u.im := by linarith
    have hUMemR : u ∈ R := ⟨by simp [hUDef5, Int.fract_nonneg], by
      have h := (Int.fract_lt_one x).le
      simpa [hUDef5] using h, by linarith⟩
    have hq : expTwoPiI (u + Complex.I * theta_mem_projective_cone) ^ (M : ℕ) = expTwoPiI (z i) := by
      rw [← expTwoPiI_sub_int (z i) intShift, ← hzu, ← add_zero ((M : ℂ) * u + _), show
        (M : ℂ) * u + Complex.I * ((M : ℂ) * theta_mem_projective_cone) + 0 = ((M : ℕ) : ℂ) * (u + Complex.I * theta_mem_projective_cone) + 0 by
          push_cast
          ring, expTwoPiI_nat_mul_add]
      simp [expTwoPiI]
    have ht : dist (expTwoPiI (z i)) 0 < radius := by
      rw [dist_zero_right]
      exact hEpsBound4 _ hImGe1
    obtain ⟨hB1, hEvalOne⟩ := hb1 ht
    have hEvalAuxEq : germRepresentative auxSeries (expTwoPiI (z i)) = discriminantRatioCuspFunction (expTwoPiI (z i)) := hB1
    have hEntry11 : germRepresentative (1 : analyticGerms) (expTwoPiI (z i)) = 1 := hEvalOne
    have hj := (hJProp5 (z i) hImGe2).1
    have hNonzero : discriminantRatioCuspFunction (expTwoPiI (z i)) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    obtain ⟨β, hβ, hg⟩ := hBetaSetProperty z hz hV u hu0 (by rw [hq, hEvalAuxEq]; exact hNonzero)
      (by rw [hq, hEvalAuxEq, hEntry11, one_div]; exact eq_inv_of_mul_eq_one_left hj)
    choose g hg' using hg
    let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then ModularGroup.T ^ intShift else g k h
    have hZEqAction : z = act2 γ (β.β u) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [act2, γ, dif_pos rfl]
        rw [changeCoordinates_T_zpow intShift (sector_mem_upper β hu0 _), hBetaCoordEq β hβ u, hzu]
        ring
      · simp only [act2, γ, dif_neg hk]
        exact hg' k hk
    have hBranchImageMem : jMap (β.β u) ∈ V.V := by
      rw [← jMap_arithmeticAction hJ1 γ (fun k => sector_mem_upper β hu0 k), ← hZEqAction]
      exact hV
    refine ⟨β, Finset.mem_filter.mpr ⟨hβ, hBranchOver β hβ u hLowerLeImU hBranchImageMem⟩, u, hUMemR, γ, ?_, hZEqAction⟩
    simp only [γ, dif_pos rfl]
    exact Subgroup.zpow_mem_zpowers _ _
  · have : (0 : ℝ) ≤ M * height := by positivity
    nlinarith

end

end ModularUnlikelyIntersections.P.SectorCovers

namespace ModularUnlikelyIntersections.P

theorem local_curve_parametrizations_of_lattice_properties (hSectorData : LatticeAndJFiberProperties) : LocalCurveParametrizations :=
  ⟨SectorCovers.local_sector_cover_holds hSectorData.2.2, SectorCovers.sector_cover_of_jFiber_orbits hSectorData.2.2⟩

end ModularUnlikelyIntersections.P
