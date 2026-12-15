/- Reading edition
Proves the modular j-function on the upper half-plane is surjective onto ℂ by showing its
image is nonempty, open by analyticity and closed via unbounded growth.
-/

module
public import P.Consequences.M.ModularJInvariantUnderSLTwoPart2
public import P.Consequences.D.DerivativesOfJAndEisensteinSeriesPart2
public import P.Consequences.J.JFunctionFundamentalDomainEstimatePart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma j_ofComplex_coe (τ : ℍ) : modularJ (ofComplex (τ : ℂ)) = modularJ τ := by
  rw [ofComplex_apply]

private lemma analyticOnNhd_j_ofComplex :
    AnalyticOnNhd ℂ (fun z : ℂ => modularJ (ofComplex z)) {z : ℂ | 0 < z.im} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_upperHalfPlaneSet
  exact (hasDerivAt_j ⟨z, hz⟩).differentiableAt.differentiableWithinAt

private lemma exists_log_norm_j_gt (r : ℝ) : ∃ τ : ℍ, r < log⁺ ‖modularJ τ‖ := by
  set t : ℝ := max 1 (|r| + 101) with ht
  have htLower : 1 ≤ t := le_max_left _ _
  have hSq : |r| + 101 ≤ t := le_max_right _ _
  have hpos : 0 < (Complex.I * t).im := by simp; linarith
  let τ : ℍ := ⟨Complex.I * t, hpos⟩
  have hfd : τ ∈ ModularGroup.fd := by
    refine ⟨?_, ?_⟩
    · change 1 ≤ normSq (Complex.I * t)
      rw [normSq_mul, normSq_I, normSq_ofReal]
      nlinarith
    · change |(Complex.I * t).re| ≤ 1 / 2
      simp
  have hMapAux4 : τ.im = t := by
    change (Complex.I * t).im = t
    simp
  have h := log_norm_j_near_two_pi_im τ hfd
  rw [hMapAux4] at h
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  refine ⟨τ, ?_⟩
  have h1 := (abs_le.1 h).1
  have h2 : t ≤ 2 * π * t := by nlinarith
  linarith [le_abs_self r]

private lemma isOpen_range_j : IsOpen (Set.range modularJ) := by
  have hU : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_im_gt 0).isPreconnected
  rcases analyticOnNhd_j_ofComplex.is_constant_or_isOpen hU with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := exists_log_norm_j_gt (log⁺ ‖w‖)
    have := hw τ τ.im_pos
    rw [j_ofComplex_coe] at this
    rw [this] at hτ
    exact lt_irrefl _ hτ
  · have himage : (fun z : ℂ => modularJ (ofComplex z)) '' {z : ℂ | 0 < z.im} = Set.range modularJ := by
      ext w
      constructor
      · rintro ⟨z, -, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨τ, τ.im_pos, j_ofComplex_coe τ⟩
    rw [← himage]
    exact h _ subset_rfl isOpen_upperHalfPlaneSet
private lemma isClosed_range_j : IsClosed (Set.range modularJ) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨x, hxS, hxw⟩ := mem_closure_iff_seq_limit.1 hw
  choose τ hτ using hxS
  choose g hg using fun n => ModularGroup.exists_smul_mem_fd (τ n)
  set σ : ℕ → ℍ := fun n => g n • τ n with hσ
  have hSigmaEq2 : ∀ n, modularJ (σ n) = x n := fun n => by rw [hσ, modular_j_smul_eq, hτ]
  obtain ⟨B, hB⟩ := hxw.norm.bddAbove_range
  have hxB : ∀ n, ‖x n‖ ≤ B := fun n => hB ⟨n, rfl⟩
  set C : ℝ := log⁺ B + 100 with hC
  have hCNonneg : 0 ≤ C := by have := posLog_nonneg (x := B); linarith
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  have him_le : ∀ n, (σ n).im ≤ C := fun n => by
    have h := (abs_le.1 (log_norm_j_near_two_pi_im (σ n) (hg n))).1
    have hlog : log⁺ ‖modularJ (σ n)‖ ≤ log⁺ B := by
      rw [hSigmaEq2]
      exact posLog_le_posLog (by linarith [norm_nonneg (x n)]) (hxB n)
    have hpos := (σ n).im_pos
    have h2 : (σ n).im ≤ 2 * π * (σ n).im := by nlinarith
    linarith
  have him_ge : ∀ n, 1 / 2 ≤ (σ n).im := fun n => by
    have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd (hg n)
    have hpos := (σ n).im_pos
    nlinarith
  have hmem : ∀ n, (σ n : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2 + C) := fun n => by
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have hTailBound := (hg n).2
    have hContRestrict : |(σ n : ℂ).re| ≤ 1 / 2 := hTailBound
    have hImAux : |(σ n : ℂ).im| ≤ C := by
      change |(σ n).im| ≤ C
      rw [abs_of_pos (σ n).im_pos]
      exact him_le n
    linarith
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  have ha : 1 / 2 ≤ a.im :=
    ge_of_tendsto ((Complex.continuous_im.tendsto a).comp hlim)
      (Eventually.of_forall fun n => him_ge (φ n))
  let τ₀ : ℍ := ⟨a, by linarith⟩
  have h₁ : Tendsto (fun n => modularJ (σ (φ n))) atTop (𝓝 (modularJ τ₀)) := by
    have hc := (hasDerivAt_j τ₀).continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, j_ofComplex_coe] using hc
  have h₂ : Tendsto (fun n => modularJ (σ (φ n))) atTop (𝓝 w) := by
    simpa only [Function.comp_def, hSigmaEq2] using hxw.comp hφ.tendsto_atTop
  exact ⟨τ₀, tendsto_nhds_unique h₁ h₂⟩

theorem j_surjective : Function.Surjective modularJ :=
  Set.range_eq_univ.1 (IsClopen.eq_univ ⟨isClosed_range_j, isOpen_range_j⟩
    (Set.range_nonempty modularJ))

end ArithmeticResults
