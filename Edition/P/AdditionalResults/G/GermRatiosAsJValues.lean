/- Reading edition
P.M36421 · How does a ratio of analytic germs become a value of the modular function j?

Let a and b be analytic germs at 0 with b ≠ 0, and write q = e^(2πiu). Then there is e ≥ 1 such that
for every m ≥ 1 there are an integer e′ ≥ 0 and an analytic germ φ with
  a(q^(em))/b(q^(em)) = j(e′ u + φ(q))  for all u with sufficiently large imaginary part,
and e′ > 0 or Im φ(0) > 0 (`GermRatioAsJ`, proof in source lines 266–280). Large Im u means that q
is small and not 0, so it is enough to know identities near 0 (29–44).

Two cases (53–88). Compare the orders of vanishing of a and b. Near 0 and away from 0 the ratio is
either y(s) with y analytic at 0, or 1/y(s) with y analytic, y(0) = 0 and y(s) ≠ 0.

Finite value (121–183). Since j is surjective, pick z₀ in the upper half-plane with j(z₀) = y(0).
P.M60410 applies to h(t) = j(z₀ + t) − y(0) and y − y(0), and gives
  j(z₀ + ψ(s)) = y(s^(m₀)).
The germ h is nonzero. Otherwise j would be constant on the upper half-plane, whereas
log |j(z)| ≥ 2π Im z − C for Im z large (136–160). Take e = m₀, e′ = 0 and φ(s) = z₀ + ψ(sᵐ).

Pole (185–264). Let I be the function `discriminantRatioCuspFunction`. It is analytic at 0 with
I(0) = 0, and j(z) I(e^(2πiz)) = 1 for Im z large. P.M60410 gives ψ with I(ψ(s)) = y(s^(m₀)). Since
y has an isolated zero at 0, ψ is a nonzero germ. Write ψ(s) = sᵏ w(s) with k ≥ 1 and w(0) ≠ 0,
and w = e^(2πiθ) for an analytic θ (90–108, 212–218). Put z = k m u + θ(qᵐ). Then e^(2πiz) = ψ(qᵐ),
hence
  1/j(z) = I(ψ(qᵐ)) = y(q^(m m₀)).
Take e = m₀, e′ = k m > 0 and φ(s) = θ(sᵐ). As θ is bounded near 0 and k m ≥ 1, Im z is large when
Im u is large, which is what the relation between j and I needs (250–260).

The facts on j come in as `JInvariantProperties` and the surjectivity statement `JSurjective`, and
lines 288–290 supply both. The freedom to choose m matters in P.M91851, where finitely many ratios
must be written with one common power of q.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs
import P.AdditionalResults.A.AnalyticReparametrizationOfGerms
import P.AdditionalResults.J.JInvariantAnalyticProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P

open Filter Topology

noncomputable section

namespace GermReparam

theorem expTwoPiI_ne_zero2 (u : ℂ) : expTwoPiI u ≠ 0 := Complex.exp_ne_zero _

theorem exp_two_pi_i_add4 (a b : ℂ) : expTwoPiI (a + b) = expTwoPiI a * expTwoPiI b := by
  unfold expTwoPiI
  rw [mul_add, Complex.exp_add]

theorem expTwoPiI_nat_mul4 (n : ℕ) (u : ℂ) : expTwoPiI ((n : ℂ) * u) = expTwoPiI u ^ n := by
  unfold expTwoPiI
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem eventually_expTwoPiI_high {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∃ minHeight : ℝ, ∀ u : ℂ, minHeight ≤ u.im → P (expTwoPiI u) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  refine ⟨-Real.log ε / (2 * Real.pi) + 1, fun u hu => hball ?_⟩
  rw [dist_zero_right, norm_expTwoPiI2]
  have hpos : 0 < 2 * Real.pi := by positivity
  have h1 : -Real.log ε / (2 * Real.pi) < u.im := by linarith
  rw [div_lt_iff₀ hpos] at h1
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) :=
        Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

theorem eventually_punctured_expTwoPiI_high {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ minHeight : ℝ, ∀ u : ℂ, minHeight ≤ u.im → P (expTwoPiI u) := by
  obtain ⟨minHeight, hY⟩ := eventually_expTwoPiI_high (eventually_nhdsWithin_iff.mp hP)
  exact ⟨minHeight, fun u hu => hY u hu (expTwoPiI_ne_zero2 u)⟩

theorem tendsto_pow_punctured (N : ℕ) (hN : N ≠ 0) :
    Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (tendsto_pow_nhds_zero_of_ne N hN).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero N hs

theorem ratio_analytic_or_reciprocal (a b : ℂ → ℂ) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (hbNotZero : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), b z = 0) :
    (∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), a s / b s = y s) ∨
      ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ a s / b s = (y s)⁻¹ := by
  obtain ⟨q, ub, hUbAnalytic, hUbZeroNeZero, hbq⟩ := hb.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hbNotZero
  have hUbEventuallyNeZero : ∀ᶠ s in 𝓝 (0 : ℂ), ub s ≠ 0 := hUbAnalytic.continuousAt.eventually_ne hUbZeroNeZero
  by_cases hAZero5 : ∀ᶠ z in 𝓝 (0 : ℂ), a z = 0
  · left
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hAZero5] with s hs
    rw [hs, zero_div]
  obtain ⟨p, unitFactor, hua, hFactorNonzero, hap⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hAZero5
  have hFactorEventuallyNeZero : ∀ᶠ s in 𝓝 (0 : ℂ), unitFactor s ≠ 0 := hua.continuousAt.eventually_ne hFactorNonzero
  rcases le_or_gt q p with hqp | hpq
  · left
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
    refine ⟨fun s => s ^ d * unitFactor s / ub s, ((analyticAt_id.pow d).mul hua).div hUbAnalytic hUbZeroNeZero, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds hUbEventuallyNeZero,
      self_mem_nhdsWithin] with s h1 h2 h3 h4
    have hsNe2 : s ≠ 0 := h4
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul, pow_add]
    field_simp
  · right
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hpq
    refine ⟨fun s => s ^ (d + 1) * ub s / unitFactor s, ((analyticAt_id.pow (d + 1)).mul hUbAnalytic).div hua
      hFactorNonzero, by simp, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds hUbEventuallyNeZero,
      nhdsWithin_le_nhds hFactorEventuallyNeZero, self_mem_nhdsWithin] with s h1 h2 h3 hEventual2 h4
    have hsNe2 : s ≠ 0 := h4
    refine ⟨by simp [hsNe2, h3, hEventual2], ?_⟩
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul]
    rw [show p + d + 1 = p + (d + 1) by ring, pow_add]
    field_simp

theorem exists_analytic_exp_two_pi_i_lift (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (hw0 : w 0 ≠ 0) :
    ∃ innerFn : ℂ → ℂ, AnalyticAt ℂ innerFn 0 ∧ ∀ᶠ s in 𝓝 0, expTwoPiI (innerFn s) = w s := by
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun s => (Complex.log (w 0) + Complex.log (w s / w 0)) / (2 * Real.pi * Complex.I),
    ?_, ?_⟩
  · apply AnalyticAt.div _ analyticAt_const h2
    apply analyticAt_const.add
    apply AnalyticAt.clog (hw.div analyticAt_const hw0)
    show w 0 / w 0 ∈ Complex.slitPlane
    rw [div_self hw0]
    exact Complex.one_mem_slitPlane
  · filter_upwards [hw.continuousAt.eventually_ne hw0] with s hs
    unfold expTwoPiI
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((Complex.log (w 0) + Complex.log (w s / w 0)) /
        (2 * Real.pi * Complex.I)) = Complex.log (w 0) + Complex.log (w s / w 0) by
      field_simp]
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_log (div_ne_zero hs hw0)]
    field_simp

theorem is_open_upper_half_plane2 : IsOpen upperHalf := isOpen_lt continuous_const Complex.continuous_im

theorem is_preconnected_upper_half_plane : IsPreconnected upperHalf := by
  have h := (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have e : {w : ℂ | (0 : ℝ) < Complex.imLm w} = upperHalf := by
    ext w
    simp [upperHalf]
  rwa [e] at h

theorem im_real_mul_I (y : ℝ) : ((y : ℂ) * Complex.I).im = y := by simp

theorem ratio_as_j_of_analytic (hJ1 : JInvariantProperties) (hJ2 : JSurjective) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L s = y s) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : analyticGerms), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ minHeight : ℝ,
      ∀ u : ℂ, minHeight ≤ u.im → L (expTwoPiI u ^ ((e * m : ℕ+) : ℕ)) = jComplex ((e' : ℂ) * u + germRepresentative φ (expTwoPiI u)) := by
  obtain ⟨tau, hTauImage⟩ := hJ2 (y 0)
  set z0 : ℂ := (tau : ℂ) with hParamEq5
  have hZZeroMem : z0 ∈ upperHalf := by
    show 0 < (tau : ℂ).im
    simpa using tau.im_pos
  have hAn : AnalyticOnNhd ℂ jComplex upperHalf := hJ1.1.1.analyticOnNhd is_open_upper_half_plane2
  have hValueAtZZero : jComplex z0 = y 0 := by rw [hParamEq5, jComplex_coe, hTauImage]
  have hH : AnalyticAt ℂ (fun t => jComplex (z0 + t) - y 0) 0 := by
    have h1 : AnalyticAt ℂ (fun t : ℂ => z0 + t) 0 := by fun_prop
    exact ((hAn z0 hZZeroMem).comp_of_eq h1 (by simp)).sub analyticAt_const
  have hDifferenceAtZero : jComplex (z0 + 0) - y 0 = 0 := by rw [add_zero, hValueAtZZero, sub_self]
  have hNonzero : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), jComplex (z0 + t) - y 0 = 0 := by
    intro hz
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      have h1 := ((continuous_sub_right z0).tendsto z0)
      rwa [sub_self] at h1
    have hEventuallyConstant : jComplex =ᶠ[𝓝 z0] fun _ => y 0 := by
      filter_upwards [hT.eventually hz] with w hw
      rw [show z0 + (w - z0) = w by ring, sub_eq_zero] at hw
      exact hw
    have hEqOnConstant := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const is_preconnected_upper_half_plane
      hZZeroMem hEventuallyConstant
    obtain ⟨minHeight, C, hY⟩ := hJ1.2.2.2.2.2
    set height : ℝ := max (max minHeight 1) ((C + Real.log ‖y 0‖ + 1) / (2 * Real.pi)) with hyv
    have hpos : 0 < 2 * Real.pi := by positivity
    have h1 : minHeight ≤ height := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : 1 ≤ height := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : (C + Real.log ‖y 0‖ + 1) / (2 * Real.pi) ≤ height := le_max_right _ _
    rw [div_le_iff₀ hpos] at h3
    have hmem : ((height : ℂ) * Complex.I) ∈ upperHalf := by
      show 0 < ((height : ℂ) * Complex.I).im
      rw [im_real_mul_I]
      linarith
    have hb := (hY ((height : ℂ) * Complex.I) (by rw [im_real_mul_I]; exact h1)).2
    rw [hEqOnConstant hmem, im_real_mul_I] at hb
    linarith
  obtain ⟨m0, ψ, hψ, hPsiProp2, hcomp⟩ := exists_reparam_comp_pow (fun t => jComplex (z0 + t) - y 0) (fun s => y s - y 0)
    hH (hy.sub analyticAt_const) hDifferenceAtZero (sub_self _) hNonzero
  refine ⟨m0, fun m => ?_⟩
  have hφ : AnalyticAt ℂ (fun s => z0 + ψ (s ^ (m : ℕ))) 0 :=
    analyticAt_const.add (analyticAt_comp_pow ψ hψ m (PNat.ne_zero m))
  refine ⟨0, germOf _ hφ, Or.inr ?_, ?_⟩
  · rw [ev_germOf]
    show 0 < (z0 + ψ ((0 : ℂ) ^ (m : ℕ))).im
    rw [zero_pow (PNat.ne_zero m), hPsiProp2, add_zero]
    exact hZZeroMem
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L (s ^ ((m0 * m : ℕ+) : ℕ)) = jComplex (germRepresentative (germOf _ hφ) s) := by
    filter_upwards [(tendsto_pow_punctured _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (rep_germOf _ hφ),
      nhdsWithin_le_nhds ((tendsto_pow_nhds_zero_of_ne (m : ℕ) (PNat.ne_zero m)).eventually hcomp)]
      with s h1 h2 h3
    rw [h1, h2]
    simp only [sub_left_inj] at h3
    rw [h3, ← pow_mul, hN]
  obtain ⟨minHeight, hHeightBound⟩ := eventually_punctured_expTwoPiI_high hP
  refine ⟨minHeight, fun u hu => ?_⟩
  rw [Nat.cast_zero, zero_mul, zero_add]
  exact hHeightBound u hu

theorem ratio_as_j_of_pole (hJ1 : JInvariantProperties) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0) (hy0 : y 0 = 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ L s = (y s)⁻¹) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : analyticGerms), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ minHeight : ℝ,
      ∀ u : ℂ, minHeight ≤ u.im → L (expTwoPiI u ^ ((e * m : ℕ+) : ℕ)) = jComplex ((e' : ℂ) * u + germRepresentative φ (expTwoPiI u)) := by
  have hAnalyticAtZero : AnalyticAt ℂ discriminantRatioCuspFunction 0 := hJ1.2.2.2.1
  have hI0 : discriminantRatioCuspFunction 0 = 0 := hJ1.2.2.2.2.1
  obtain ⟨minHeight, C, hY⟩ := hJ1.2.2.2.2.2
  have hNonzero : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), discriminantRatioCuspFunction z = 0 := by
    intro hz
    obtain ⟨yBound5, hBoundSpec7⟩ := eventually_expTwoPiI_high hz
    have h1 : minHeight ≤ ((max minHeight yBound5 : ℝ) * Complex.I : ℂ).im := by
      rw [im_real_mul_I]; exact le_max_left _ _
    have h2 : yBound5 ≤ ((max minHeight yBound5 : ℝ) * Complex.I : ℂ).im := by
      rw [im_real_mul_I]; exact le_max_right _ _
    have h3 := (hY _ h1).1
    rw [hBoundSpec7 _ h2, mul_zero] at h3
    exact zero_ne_one h3
  obtain ⟨m0, ψ, hψ, hPsiProp2, hcomp⟩ := exists_reparam_comp_pow discriminantRatioCuspFunction y hAnalyticAtZero hy hI0 hy0 hNonzero
  have hNotEventuallyZero : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = 0 := by
    intro hz
    have hE : ∀ᶠ s in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hcomp,
        (tendsto_pow_punctured _ (PNat.ne_zero m0)).eventually hL] with s h1 h2 h3
      rw [h1, hI0] at h2
      exact h3.1 h2.symm
    obtain ⟨_, h⟩ := hE.exists
    exact h
  obtain ⟨k, w, hw, hw0, hPsiFactorization⟩ := hψ.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hNotEventuallyZero
  have hk : k ≠ 0 := by
    rintro rfl
    have h1 := hPsiFactorization.self_of_nhds
    rw [hPsiProp2, sub_zero, pow_zero, one_smul] at h1
    exact hw0 h1.symm
  obtain ⟨innerFn, hLiftAnalytic, hee⟩ := exists_analytic_exp_two_pi_i_lift w hw hw0
  refine ⟨m0, fun m => ?_⟩
  have hm : (m : ℕ) ≠ 0 := PNat.ne_zero m
  have hφ : AnalyticAt ℂ (fun s => innerFn (s ^ (m : ℕ))) 0 := analyticAt_comp_pow innerFn hLiftAnalytic m hm
  refine ⟨k * m, germOf _ hφ, Or.inl (Nat.pos_of_ne_zero (mul_ne_zero hk hm)), ?_⟩
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  set B : ℝ := ‖innerFn 0‖ + 1 with hB
  have hEventuallyNormLtB : ∀ᶠ t in 𝓝 (0 : ℂ), ‖innerFn t‖ < B :=
    hLiftAnalytic.continuousAt.norm.tendsto.eventually_lt_const (by rw [hB]; linarith)
  have hTm := tendsto_pow_nhds_zero_of_ne (m : ℕ) hm
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      germRepresentative (germOf _ hφ) s = innerFn (s ^ (m : ℕ)) ∧
      ψ (s ^ (m : ℕ)) = (s ^ (m : ℕ) - 0) ^ k • w (s ^ (m : ℕ)) ∧
      expTwoPiI (innerFn (s ^ (m : ℕ))) = w (s ^ (m : ℕ)) ∧
      discriminantRatioCuspFunction (ψ (s ^ (m : ℕ))) = y ((s ^ (m : ℕ)) ^ (m0 : ℕ)) ∧
      L (s ^ ((m0 * m : ℕ+) : ℕ)) = (y (s ^ ((m0 * m : ℕ+) : ℕ)))⁻¹ ∧
      ‖innerFn (s ^ (m : ℕ))‖ < B := by
    filter_upwards [nhdsWithin_le_nhds (rep_germOf _ hφ), nhdsWithin_le_nhds (hTm.eventually hPsiFactorization),
      nhdsWithin_le_nhds (hTm.eventually hee), nhdsWithin_le_nhds (hTm.eventually hcomp),
      (tendsto_pow_punctured _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (hTm.eventually hEventuallyNormLtB)] with s h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5.2, h6⟩
  obtain ⟨yBound5, hBoundSpec7⟩ := eventually_punctured_expTwoPiI_high hP
  refine ⟨max (max yBound5 0) (minHeight + B), fun u hu => ?_⟩
  have hu1 : yBound5 ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu0 : 0 ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu2 : minHeight + B ≤ u.im := le_trans (le_max_right _ _) hu
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hBoundSpec7 u hu1
  set q := expTwoPiI u with hq
  set z : ℂ := ((k * m : ℕ) : ℂ) * u + germRepresentative (germOf _ hφ) q with hz
  have hPsiEval3 : expTwoPiI z = ψ (q ^ (m : ℕ)) := by
    rw [hz, exp_two_pi_i_add4, expTwoPiI_nat_mul4, h1, h3, h2, ← hq, sub_zero, smul_eq_mul, ← pow_mul, mul_comm k]
  have hHeightLeIm : minHeight ≤ z.im := by
    have e1 : z.im = ((k * m : ℕ) : ℝ) * u.im + (innerFn (q ^ (m : ℕ))).im := by
      rw [hz, h1, Complex.add_im, Complex.mul_im]
      simp
    have e2 : 1 ≤ ((k * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hk hm)
    have hImLeScaledIm : u.im ≤ ((k * m : ℕ) : ℝ) * u.im := le_mul_of_one_le_left hu0 e2
    have hNegNormLeIm : -‖innerFn (q ^ (m : ℕ))‖ ≤ (innerFn (q ^ (m : ℕ))).im :=
      neg_le_of_abs_le (Complex.abs_im_le_norm _)
    rw [e1]
    linarith
  have hj := (hY z hHeightLeIm).1
  rw [hPsiEval3, h4, ← pow_mul, ← hN] at hj
  rw [h5]
  exact (eq_inv_of_mul_eq_one_left hj).symm

theorem germ_ratio_as_j_proof (hJ1 : JInvariantProperties) (hJ2 : JSurjective) : GermRatioAsJ := by
  intro a b hb
  obtain ⟨a', ha', hRepA, -⟩ := exists_representative a
  obtain ⟨b', hb', hfb, -⟩ := exists_representative b
  have hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), germRepresentative a s / germRepresentative b s = a' s / b' s := by
    filter_upwards [nhdsWithin_le_nhds hRepA, nhdsWithin_le_nhds hfb] with s h1 h2
    rw [h1, h2]
  rcases ratio_analytic_or_reciprocal a' b' ha' hb' (not_eventually_zero_of_ne_zero b hb b' hfb) with
    ⟨y, hy, hr⟩ | ⟨y, hy, hy0, hr⟩
  · refine ratio_as_j_of_analytic hJ1 hJ2 (fun s => germRepresentative a s / germRepresentative b s) y hy ?_
    filter_upwards [hL, hr] with s h1 h2
    exact h1.trans h2
  · refine ratio_as_j_of_pole hJ1 (fun s => germRepresentative a s / germRepresentative b s) y hy hy0 ?_
    filter_upwards [hL, hr] with s h1 h2
    exact ⟨h2.1, h1.trans h2.2⟩

end GermReparam

theorem germ_ratio_as_j_of_facts (hJ1 : JInvariantProperties) (hJ2 : JSurjective) : GermRatioAsJ := GermReparam.germ_ratio_as_j_proof hJ1 hJ2

theorem reparam_and_ratio_of_facts (hJ1 : JInvariantProperties) (hJ2 : JSurjective) : ReparametrizationAndJRatio := ⟨analytic_reparametrization_holds, germ_ratio_as_j_of_facts hJ1 hJ2⟩

theorem germ_ratio_as_j_holds : GermRatioAsJ := germ_ratio_as_j_of_facts ModularUnlikelyIntersections.J.jInvariantProperties ModularUnlikelyIntersections.J.jScaled_surjective

theorem reparametrization_and_ratio_holds : ReparametrizationAndJRatio := reparam_and_ratio_of_facts ModularUnlikelyIntersections.J.jInvariantProperties ModularUnlikelyIntersections.J.jScaled_surjective

end

end ModularUnlikelyIntersections.P
