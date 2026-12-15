/- Reading edition
Proves analytic facts about the map u ↦ e^{2πiu} and modular branches, including
periodicity identities, decay for large imaginary part, meromorphic q-expansions, and
persistence of polynomial vanishing along branch pieces.
-/

import Mathlib
import P.AdditionalResults.S.SectorPiecesInUpperHalfPlane
import P.AdditionalResults.C.CauchyTaylorFoundations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P.SectorCovers

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem exists_upper_bound_finset {α : Type*} (s : Finset α) (f : α → ℝ) : ∃ Y : ℝ, ∀ a ∈ s, f a ≤ Y :=
  ⟨∑ a ∈ s, |f a|, fun a ha =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |f a|) (fun _ _ => abs_nonneg _) ha)⟩

theorem expTwoPiI_ne_zero2 (u : ℂ) : expTwoPiI u ≠ 0 := Complex.exp_ne_zero _

theorem differentiable_expTwoPiI : Differentiable ℂ expTwoPiI := fun u =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I))).cexp

theorem expTwoPiI_nat_mul_add (e : ℕ) (u w : ℂ) : expTwoPiI ((e : ℂ) * u + w) = expTwoPiI u ^ e * expTwoPiI w := by
  unfold expTwoPiI
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem exists_im_bound_norm_expTwoPiI_lt {ε : ℝ} (hε : 0 < ε) : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ u : ℂ, Y ≤ u.im → ‖expTwoPiI u‖ < ε := by
  refine ⟨|Real.log ε| + 1, by positivity, fun u hu => ?_⟩
  rw [norm_expTwoPiI2]
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) := by
        apply Real.exp_lt_exp.mpr
        have h1 : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
        have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have h3 : 0 ≤ u.im := by linarith [abs_nonneg (Real.log ε)]
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) h3]
    _ = ε := Real.exp_log hε

theorem exists_jInvariant_ne (hJ1 : JInvariantProperties) (c : ℂ) : ∃ z ∈ upperHalf, jComplex z ≠ c := by
  obtain ⟨approxPoint, C, hY⟩ := hJ1.2.2.2.2.2
  have hm := le_max_right approxPoint (0 : ℝ)
  have hm' := le_max_left approxPoint (0 : ℝ)
  have ha := abs_nonneg C
  have hb := abs_nonneg (Real.log ‖c‖)
  set y : ℝ := max approxPoint 0 + |C| + |Real.log ‖c‖| + 1 with hy
  have hIm : (Complex.I * (y : ℂ)).im = y := by simp
  have hy0 : 0 < y := by linarith
  refine ⟨Complex.I * y, by show 0 < (Complex.I * (y : ℂ)).im; rw [hIm]; exact hy0, fun h => ?_⟩
  have hb2 := (hY (Complex.I * y) (by rw [hIm]; linarith)).2
  rw [h, hIm] at hb2
  have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [le_abs_self C, le_abs_self (Real.log ‖c‖), mul_nonneg (sub_nonneg.mpr h2) hy0.le]

theorem jInvariant_image_open_infinite (hJ1 : JInvariantProperties) {U : Set ℂ} (hUo : IsOpen U) (hSubsetUpper : U ⊆ upperHalf)
    (hNonzero : U.Nonempty) : (jComplex '' U).Infinite := by
  intro hfin
  obtain ⟨w, hw⟩ := hNonzero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo w hw
  have hcont : ContinuousOn jComplex (ball w ε) := hJ1.1.1.continuousOn.mono (hball.trans hSubsetUpper)
  have hconst : ∀ x ∈ ball w ε, jComplex x = jComplex w := fun x hx =>
    (convex_ball w ε).isPreconnected.constant_of_mapsTo hfin.isDiscrete hcont
      (fun y hy => ⟨y, hball hy, rfl⟩) hx (mem_ball_self hε)
  have hA : AnalyticOnNhd ℂ (fun z => jComplex z - jComplex w) upperHalf :=
    (hJ1.1.1.sub (differentiableOn_const _)).analyticOnNhd ModularUnlikelyIntersections.A.AnalyticFoundations.is_open_upper_half_plane
  have hEventually25 : (fun z => jComplex z - jComplex w) =ᶠ[𝓝 w] 0 := by
    filter_upwards [ball_mem_nhds w hε] with x hx
    simp [hconst x hx]
  have heq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    ModularUnlikelyIntersections.A.AnalyticFoundations.isPreconnected_upper (hSubsetUpper hw) hEventually25
  obtain ⟨z, hz, hNonzero⟩ := exists_jInvariant_ne hJ1 (jComplex w)
  exact hNonzero (sub_eq_zero.mp (heq hz))

theorem meromorphicAt_mvPolynomial_eval {n : ℕ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, MeromorphicAt (m k) 0)
    (F : MvPolynomial (Fin n) ℂ) :
    MeromorphicAt (fun q => MvPolynomial.eval (fun k => m k q) F) 0 := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using MeromorphicAt.const a 0
  | add p r hp hr =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p + r)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) +
          (fun q => MvPolynomial.eval (fun k => m k q) r) := by
      funext q
      simp
    rw [h]
    exact hp.add hr
  | mul_X p k hp =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p * MvPolynomial.X k)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) * m k := by
      funext q
      simp
    rw [h]
    exact hp.mul (hm k)

theorem differentiable_on_polynomial_eval {n : ℕ} {U : Set ℂ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, DifferentiableOn ℂ (m k) U)
    (F : MvPolynomial (Fin n) ℂ) :
    DifferentiableOn ℂ (fun q => MvPolynomial.eval (fun k => m k q) F) U := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using differentiableOn_const a
  | add p r hp hr =>
    refine (hp.add hr).congr ?_
    intro x _
    simp
  | mul_X p k hp =>
    refine (hp.mul (hm k)).congr ?_
    intro x _
    simp

theorem differentiableOn_jInvariant_branch (hJ1 : JInvariantProperties) {n : ℕ} (P : UpperHalfPlaneParametrization n) (k : Fin n) :
    DifferentiableOn ℂ (fun u => jComplex (P.β u k)) upperHalf := by
  intro u hu
  have hφ : DifferentiableAt ℂ (P.φ k) (expTwoPiI u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (exp_two_pi_i_mem_unit_ball2 hu))
  have h1 : DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (expTwoPiI u)) u :=
    (differentiableAt_id.const_mul _).add (hφ.comp u (differentiable_expTwoPiI u))
  have h2 : DifferentiableAt ℂ jComplex (P.β u k) :=
    hJ1.1.1.differentiableAt (ModularUnlikelyIntersections.A.AnalyticFoundations.is_open_upper_half_plane.mem_nhds (sector_mem_upper P hu k))
  exact (h2.comp u h1).differentiableWithinAt

theorem exists_meromorphic_q_expansion (hJ1 : JInvariantProperties) {n : ℕ} (P : UpperHalfPlaneParametrization n) (k : Fin n) :
    ∃ m : ℂ → ℂ, MeromorphicAt m 0 ∧ ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → jComplex (P.β u k) = m (expTwoPiI u) := by
  have hφ : AnalyticAt ℂ (P.φ k) 0 :=
    (P.diff k).analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases he : P.e k = 0
  · have hH : P.φ k 0 ∈ upperHalf := lt_of_lt_of_le P.hBoundPos (P.hBoundSpec k 0 h0)
    have hj : AnalyticAt ℂ jComplex (P.φ k 0) :=
      hJ1.1.1.analyticAt (ModularUnlikelyIntersections.A.AnalyticFoundations.is_open_upper_half_plane.mem_nhds hH)
    refine ⟨fun q => jComplex (P.φ k q), (hj.comp hφ).meromorphicAt, 0, fun u _ => ?_⟩
    simp [UpperHalfPlaneParametrization.β, he]
  · obtain ⟨approxPoint, C, hY⟩ := hJ1.2.2.2.2.2
    have hee : AnalyticAt ℂ expTwoPiI (P.φ k 0) := differentiable_expTwoPiI.analyticAt _
    have hAnalytic : AnalyticAt ℂ (fun q => q ^ P.e k * expTwoPiI (P.φ k q)) 0 :=
      (analyticAt_id.pow _).mul (hee.comp hφ)
    have hZero : (fun q : ℂ => q ^ P.e k * expTwoPiI (P.φ k q)) 0 = 0 := by simp [he]
    have hh : AnalyticAt ℂ (fun q => discriminantRatioCuspFunction (q ^ P.e k * expTwoPiI (P.φ k q))) 0 :=
      AnalyticAt.comp_of_eq (g := discriminantRatioCuspFunction) hJ1.2.2.2.1 hAnalytic hZero
    refine ⟨fun q => (discriminantRatioCuspFunction (q ^ P.e k * expTwoPiI (P.φ k q)))⁻¹, hh.meromorphicAt.inv, max approxPoint 1,
      fun u hu => ?_⟩
    have hu1 : 1 ≤ u.im := le_trans (le_max_right _ _) hu
    have huH : u ∈ upperHalf := show 0 < u.im by linarith
    have hAux := lower_bound_le_beta_im P huH k
    have hbe : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (expTwoPiI u)).im := by
      simp [UpperHalfPlaneParametrization.β, Complex.add_im, Complex.mul_im]
    have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    have hImBound := P.hBoundSpec k (expTwoPiI u) (exp_two_pi_i_mem_unit_ball2 huH)
    have hImLower : approxPoint ≤ (P.β u k).im := by
      rw [hbe]
      nlinarith [le_max_left approxPoint 1, P.hBoundPos, mul_le_mul_of_nonneg_right he1 (by linarith : (0:ℝ) ≤ u.im)]
    have h1 := (hY (P.β u k) hImLower).1
    have h2 : expTwoPiI (P.β u k) = expTwoPiI u ^ P.e k * expTwoPiI (P.φ k (expTwoPiI u)) := expTwoPiI_nat_mul_add _ _ _
    rw [h2] at h1
    exact eq_inv_of_mul_eq_one_left h1

theorem dichotomy2 (hJ1 : JInvariantProperties) {n : ℕ} (P : UpperHalfPlaneParametrization n) (F : MvPolynomial (Fin n) ℂ) :
    (∀ u ∈ upperHalf, MvPolynomial.eval (jMap (P.β u)) F = 0) ∨
      ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (jMap (P.β u)) F ≠ 0 := by
  choose m hm hYLeM hEval47 using exists_meromorphic_q_expansion hJ1 P
  obtain ⟨lowerBound, hLowerSpec⟩ := exists_upper_bound_finset Finset.univ hYLeM
  have key : ∀ u : ℂ, lowerBound ≤ u.im →
      MvPolynomial.eval (jMap (P.β u)) F = MvPolynomial.eval (fun k => m k (expTwoPiI u)) F := by
    intro u hu
    rw [show jMap (P.β u) = fun k => m k (expTwoPiI u) from
      funext fun k => hEval47 k u ((hLowerSpec k (Finset.mem_univ _)).trans hu)]
  rcases (meromorphicAt_mvPolynomial_eval m hm F).eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨threshold15, _, hee⟩ := exists_im_bound_norm_expTwoPiI_lt hε
    set Y := max (max lowerBound threshold15) 1 with hYDef
    have hz : ∀ u : ℂ, Y < u.im → MvPolynomial.eval (jMap (P.β u)) F = 0 := fun u hu => by
      have h1 : lowerBound ≤ u.im := by linarith [le_max_left lowerBound threshold15, le_max_left (max lowerBound threshold15) 1]
      have h2 : threshold15 ≤ u.im := by linarith [le_max_right lowerBound threshold15, le_max_left (max lowerBound threshold15) 1]
      rw [key u h1]
      exact hball (by rw [dist_zero_right]; exact hee u h2)
        (Set.mem_compl_singleton_iff.mpr (expTwoPiI_ne_zero2 u))
    have hA : AnalyticOnNhd ℂ (fun u => MvPolynomial.eval (jMap (P.β u)) F) upperHalf :=
      (differentiable_on_polynomial_eval (fun k u => jComplex (P.β u k)) (fun k => differentiableOn_jInvariant_branch hJ1 P k) F).analyticOnNhd
        ModularUnlikelyIntersections.A.AnalyticFoundations.is_open_upper_half_plane
    have hOneLeY3 : (1 : ℝ) ≤ Y := le_max_right _ _
    have hu0 : (Complex.I * ((Y + 1 : ℝ) : ℂ)).im = Y + 1 := by simp
    have hEventually25 : (fun u => MvPolynomial.eval (jMap (P.β u)) F) =ᶠ[𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ))] 0 := by
      have hO : {u : ℂ | Y < u.im} ∈ 𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ)) :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by
          show Y < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im
          rw [hu0]
          linarith)
      filter_upwards [hO] with u hu using hz u hu
    intro u hu
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero ModularUnlikelyIntersections.A.AnalyticFoundations.isPreconnected_upper
      (show 0 < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im by rw [hu0]; linarith) hEventually25 hu
  · right
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨threshold15, _, hee⟩ := exists_im_bound_norm_expTwoPiI_lt hε
    refine ⟨max lowerBound threshold15, fun u hu => ?_⟩
    rw [key u (le_trans (le_max_left _ _) hu)]
    exact hball (by rw [dist_zero_right]; exact hee u (le_trans (le_max_right _ _) hu))
      (Set.mem_compl_singleton_iff.mpr (expTwoPiI_ne_zero2 u))

theorem exists_im_bound_zero_locus_persists (hJ1 : JInvariantProperties) {n : ℕ} (B : Finset (UpperHalfPlaneParametrization n))
    (G : Finset (MvPolynomial (Fin n) ℂ)) :
    ∃ Y : ℝ, ∀ P ∈ B, ∀ u : ℂ, Y ≤ u.im → jMap (P.β u) ∈ commonZeros G →
      ∀ u' ∈ upperHalf, jMap (P.β u') ∈ commonZeros G := by
  have h : ∀ (P : UpperHalfPlaneParametrization n) (F : MvPolynomial (Fin n) ℂ), ∃ Y : ℝ,
      (∀ u ∈ upperHalf, MvPolynomial.eval (jMap (P.β u)) F = 0) ∨
        ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (jMap (P.β u)) F ≠ 0 := by
    intro P F
    rcases dichotomy2 hJ1 P F with h | ⟨Y, hY⟩
    exacts [⟨0, Or.inl h⟩, ⟨Y, Or.inr hY⟩]
  choose bound27 hAlt2 using h
  obtain ⟨Y, hY⟩ := exists_upper_bound_finset (B ×ˢ G) (fun p => bound27 p.1 p.2)
  refine ⟨Y, fun P hP u hu hV u' hu' F hF => ?_⟩
  rcases hAlt2 P F with h | h
  · exact h u' hu'
  · exact absurd (hV F hF) (h u ((hY (P, F) (Finset.mem_product.mpr ⟨hP, hF⟩)).trans hu))

theorem over_of_const_coords_infinite_image {n : ℕ} (V : AlgebraicCurveData n) (P : UpperHalfPlaneParametrization n) (i : Fin n)
    (hconst : ∀ k, k ∉ V.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ upperHalf, P.β u k = z)
    (hinf : (jComplex '' ((fun u => P.β u i) '' upperHalf)).Infinite)
    (hV : ∀ u ∈ upperHalf, jMap (P.β u) ∈ V.V) : Over P V := by
  refine ⟨hV, hconst, fun k hk ⟨w, hw⟩ => hinf ?_⟩
  refine ((V.fibre k hk (jComplex w)).image (fun x => x i)).subset ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨jMap (P.β u), ⟨hV u hu, by simp [jMap, hw u hu]⟩, rfl⟩

end ModularUnlikelyIntersections.P.SectorCovers
