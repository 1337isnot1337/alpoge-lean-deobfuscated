/- Reading edition
Converts local vanishing of order μ at marked fiber points into a global bound on ‖f‖² by
exponential weight times a product of normalized distance ratios.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Core.WeightedVanishingBound
open Hyperbolic2 (ComplexVec normSq2)

variable {N : ℕ} {Y : Type} [TopologicalSpace Y]

private def normalizedSquaredDistance (R : BranchedDomain Y N) (ξ : ComplexVec N) (e : Y → ℂ) (w : Y) : ℝ :=
  (normSq2 (R.p w - ξ) + ‖1 - e w‖ ^ 2) / (1 + normSq2 (R.p w) + ‖1 - e w‖ ^ 2)

private lemma sum_norm_sq_nonneg4 (u : ComplexVec N) : 0 ≤ normSq2 u := Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_sq_le_sum_norm_sq6 (u : ComplexVec N) : ‖u‖ ^ 2 ≤ normSq2 u := by
  have h : ‖u‖ ≤ Real.sqrt (normSq2 u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine (Real.le_sqrt (norm_nonneg _) (sum_norm_sq_nonneg4 u)).2 ?_
    exact Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (sum_norm_sq_nonneg4 u)).1 h

private lemma sum_sq_le_card_mul_norm_sq (u : ComplexVec N) : normSq2 u ≤ N * ‖u‖ ^ 2 := by
  unfold normSq2
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin N, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
    _ = N * ‖u‖ ^ 2 := by simp

private lemma sum_sq_le_two_shift (v ξ : ComplexVec N) : normSq2 v ≤ 2 * normSq2 (v - ξ) + 2 * normSq2 ξ := by
  unfold normSq2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖v i‖ ≤ ‖(v - ξ) i‖ + ‖ξ i‖ := by
    simpa [Pi.sub_apply] using norm_le_norm_sub_add (v i) (ξ i)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖(v - ξ) i‖ - ‖ξ i‖)]

private lemma continuous_sum_norm_sq : Continuous (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2; fun_prop

omit [TopologicalSpace Y] in
private lemma normalized_distance_denominator_pos (R : BranchedDomain Y N) (e : Y → ℂ) (w : Y) : 0 < 1 + normSq2 (R.p w) + ‖1 - e w‖ ^ 2 := by
  have := sum_norm_sq_nonneg4 (R.p w); positivity

omit [TopologicalSpace Y] in
private lemma boundary_error_nonneg (R : BranchedDomain Y N) (ξ : ComplexVec N) (e : Y → ℂ) (w : Y) : 0 ≤ normalizedSquaredDistance R ξ e w := by
  unfold normalizedSquaredDistance; have := sum_norm_sq_nonneg4 (R.p w - ξ); have := normalized_distance_denominator_pos R e w; positivity

private lemma le_ratio_of_mul_le {m a t P : ℝ} (hm : m ≤ 1) (ht : 0 ≤ t) (hP : 0 ≤ P) (h : m * (1 + P) ≤ a) :
    m ≤ (a + t) / (1 + P + t) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma continuousOn_distance_ratio (hS : BranchedDomainBasicProperties) {R : BranchedDomain Y N} (hR : R.IsFiniteCover) (ξ : ComplexVec N) {e : Y → ℂ}
    (he : R.IsRegularAlong e) : ContinuousOn (normalizedSquaredDistance R ξ e) R.Ω := by
  obtain ⟨hp, -, -, -, -, hEdgeSpec, -, -⟩ := hS N Y R hR
  have hCont := hEdgeSpec e he
  have h1 : ContinuousOn (fun w => ‖1 - e w‖ ^ 2) R.Ω := ((continuousOn_const.sub hCont).norm).pow 2
  refine ContinuousOn.div ((continuous_sum_norm_sq.comp_continuousOn (hp.sub continuousOn_const)).add h1)
    ((continuousOn_const.add (continuous_sum_norm_sq.comp_continuousOn hp)).add h1) fun w _ => (normalized_distance_denominator_pos R e w).ne'

private lemma ratio_bounded_below_off_nbhds (hS : BranchedDomainBasicProperties) {R : BranchedDomain Y N} (hR : R.IsFiniteCover) {ξ : ComplexVec N}
    {e : Y → ℂ} (hξ : MvPolynomial.eval ξ R.Δ ≠ 0) (he : R.IsRegularAlong e) (hPairZeroOne : ∀ w ∈ R.stableLead ξ, e w = 0 ∨ e w = 1)
    (V : Y → Set Y) (hV : ∀ w ∈ R.stableLead ξ, e w = 1 → V w ∈ 𝓝[R.Ω] w) :
    ∃ c > 0, ∀ w ∈ R.Ω, c ≤ normalizedSquaredDistance R ξ e w ∨ ∃ w₀ ∈ R.stableLead ξ, e w₀ = 1 ∧ w ∈ V w₀ := by
  obtain ⟨-, -, hOpen, -, -, -, -, -⟩ := hS N Y R hR
  have hopen : IsOpen {ζ : ComplexVec N | MvPolynomial.eval ζ R.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen ξ hξ
  obtain ⟨σ, hσ, hbij⟩ := hOpen (ball ξ ρ) isOpen_ball (convex_ball ξ ρ) fun ζ hζ => hball hζ
  have hXiBall : ξ ∈ ball ξ ρ := mem_ball_self hρ
  have hEventual : ∀ k, ∀ᶠ ζ in 𝓝 ξ,
      (e (σ k ξ) = 1 → σ k ζ ∈ V (σ k ξ)) ∧ (e (σ k ξ) = 0 → ‖e (σ k ζ)‖ < 1 / 2) := by
    intro k
    have hmem : σ k ξ ∈ R.stableLead ξ := (hbij ξ hXiBall).mapsTo (mem_univ k)
    obtain ⟨-, hcont, hmaps⟩ := hσ k
    have hca : ContinuousAt (σ k) ξ := hcont.continuousAt (isOpen_ball.mem_nhds hXiBall)
    refine Filter.Eventually.and ?_ ?_
    · by_cases h1 : e (σ k ξ) = 1
      · have ht : Tendsto (σ k) (𝓝 ξ) (𝓝[R.Ω] (σ k ξ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨hca, ?_⟩
          filter_upwards [isOpen_ball.mem_nhds hXiBall] with ζ hζ using (hmaps ζ hζ).1
        filter_upwards [ht (hV _ hmem h1)] with ζ hζ using fun _ => hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h1
    · by_cases h0 : e (σ k ξ) = 0
      · have hd : ContinuousAt (e ∘ σ k) ξ :=
          (he _ _ (hσ k)).continuousOn.continuousAt (isOpen_ball.mem_nhds hXiBall)
        have ht : Tendsto (e ∘ σ k) (𝓝 ξ) (𝓝 0) := by
          have := hd.tendsto; rwa [Function.comp_apply, h0] at this
        filter_upwards [ht (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with ζ hζ
        intro _; simpa using hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h0
  obtain ⟨δ, hδ, hBallEstimates⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 hEventual)
  set δ' := min (min δ ρ) 1 with hDiffPos
  have hDeltaPos2 : 0 < δ' := lt_min (lt_min hδ hρ) one_pos
  set s := normSq2 ξ
  have hs : 0 ≤ s := sum_norm_sq_nonneg4 ξ
  set d := δ' ^ 2
  have hd : 0 < d := by positivity
  set M : ℝ := 1 + 2 * N + 2 * s
  have hM : 0 < M := by positivity
  set m₁ : ℝ := 1 / (2 + (1 + 2 * s) / d)
  set m₂ : ℝ := 1 / (4 * M + 1)
  have hm₁ : 0 < m₁ := by positivity
  have hm₂ : 0 < m₂ := by positivity
  refine ⟨min (min 1 m₁) m₂, lt_min (lt_min one_pos hm₁) hm₂, fun w hw => ?_⟩
  have hc1 : min (min 1 m₁) m₂ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hSqNonneg : 0 ≤ ‖1 - e w‖ ^ 2 := by positivity
  have hP0 : 0 ≤ normSq2 (R.p w) := sum_norm_sq_nonneg4 _
  have ha0 : 0 ≤ normSq2 (R.p w - ξ) := sum_norm_sq_nonneg4 _
  have hP2 := sum_sq_le_two_shift (R.p w) ξ
  by_cases hDistGe : δ' ≤ ‖R.p w - ξ‖
  · left
    refine le_ratio_of_mul_le hc1 hSqNonneg hP0 ?_
    have hDLe : d ≤ normSq2 (R.p w - ξ) :=
      (pow_le_pow_left₀ hDeltaPos2.le hDistGe 2).trans (norm_sq_le_sum_norm_sq6 _)
    have h1 : 1 ≤ normSq2 (R.p w - ξ) / d := (one_le_div hd).2 hDLe
    have hMLe : m₁ * (1 + 2 * normSq2 (R.p w - ξ) + 2 * s) ≤ normSq2 (R.p w - ξ) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have : normSq2 (R.p w - ξ) * ((1 + 2 * s) / d) = (1 + 2 * s) * (normSq2 (R.p w - ξ) / d) := by ring
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + 2 * s)]
    calc min (min 1 m₁) m₂ * (1 + normSq2 (R.p w)) ≤ m₁ * (1 + 2 * normSq2 (R.p w - ξ) + 2 * s) := by
          apply mul_le_mul ((min_le_left _ _).trans (min_le_right _ _)) (by linarith) (by positivity) hm₁.le
      _ ≤ _ := hMLe
  · rw [not_le] at hDistGe
    have hBallDelta : R.p w ∈ ball ξ δ := by
      rw [mem_ball, dist_eq_norm]; exact hDistGe.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hBallRho : R.p w ∈ ball ξ ρ := by
      rw [mem_ball, dist_eq_norm]; exact hDistGe.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hwf : w ∈ R.stableLead (R.p w) := ⟨hw, Set.mem_singleton _⟩
    obtain ⟨k, -, hk⟩ := (hbij _ hBallRho).surjOn hwf
    have hk' : σ k (R.p w) = w := hk
    have hmem : σ k ξ ∈ R.stableLead ξ := (hbij ξ hXiBall).mapsTo (mem_univ k)
    obtain ⟨hA, hB⟩ := hBallEstimates (by rwa [mem_ball] at hBallDelta) k
    rcases hPairZeroOne _ hmem with h0 | h1
    · left
      have hENormLt : ‖e w‖ < 1 / 2 := by rw [← hk']; exact hB h0
      have hHalfLe : 1 / 2 ≤ ‖1 - e w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (e w); simp at this; linarith
      have ht : 1 / 4 ≤ ‖1 - e w‖ ^ 2 := by nlinarith
      have hNormLe : ‖R.p w - ξ‖ ≤ 1 := hDistGe.le.trans (min_le_right _ _)
      have haN : normSq2 (R.p w - ξ) ≤ N := by
        have := sum_sq_le_card_mul_norm_sq (R.p w - ξ)
        have : ‖R.p w - ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (R.p w - ξ)]
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have hMBound : 1 + normSq2 (R.p w) ≤ M := by simp only [M]; linarith
      unfold normalizedSquaredDistance
      rw [le_div_iff₀ (normalized_distance_denominator_pos R e w)]
      have hMinLe : min (min 1 m₁) m₂ ≤ m₂ := min_le_right _ _
      have hMEq : m₂ * (4 * M + 1) = 1 := by simp only [m₂]; field_simp
      have hmTwoLeOne : m₂ ≤ 1 := by
        rw [show m₂ = 1 / (4 * M + 1) from rfl, div_le_one (by positivity)]; linarith
      calc min (min 1 m₁) m₂ * (1 + normSq2 (R.p w) + ‖1 - e w‖ ^ 2)
          ≤ m₂ * (M + ‖1 - e w‖ ^ 2) := by
            apply mul_le_mul hMinLe (by linarith) (by positivity) hm₂.le
        _ ≤ normSq2 (R.p w - ξ) + ‖1 - e w‖ ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hmTwoLeOne)]
    · right
      exact ⟨σ k ξ, hmem, h1, hk' ▸ hA h1⟩

private lemma local_weighted_vanishing_bound (hS : BranchedDomainBasicProperties) {r : ℕ} {R : BranchedDomain Y N} (hR : R.IsFiniteCover)
    (ξ : Fin r → ComplexVec N) (e : Fin r → Y → ℂ) (he : ∀ j, R.IsRegularAlong (e j))
    (hdisj : ∀ j k w, w ∈ R.stableLead (ξ j) → e j w = 1 → w ∈ R.stableLead (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} (μ : ℕ) {j : Fin r} {w₀ : Y}
    (hw₀ : w₀ ∈ R.stableLead (ξ j)) (h1 : e j w₀ = 1) (hWitness : R.VanishesAt2 f w₀ μ) :
    ∃ K : ℝ, ∀ᶠ w in 𝓝[R.Ω] w₀, ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, normalizedSquaredDistance R (ξ k) (e k) w ^ μ) := by
  classical
  obtain ⟨hp, -, -, -, -, hEdgeSpec, -, -⟩ := hS N Y R hR
  have hwMem4 : w₀ ∈ R.Ω := hw₀.1
  have hwImage : R.p w₀ = ξ j := hw₀.2
  obtain ⟨hTFirst, hTSecond⟩ := hWitness
  have hRatioPos : ∀ k, k ≠ j → 0 < normalizedSquaredDistance R (ξ k) (e k) w₀ := by
    intro k hk
    unfold normalizedSquaredDistance
    refine div_pos ?_ (normalized_distance_denominator_pos R (e k) w₀)
    rcases (add_nonneg (sum_norm_sq_nonneg4 (R.p w₀ - ξ k)) (sq_nonneg ‖1 - e k w₀‖)).lt_or_eq with h | h
    · exact h
    · exfalso
      have ha : normSq2 (R.p w₀ - ξ k) = 0 := by
        have := sum_norm_sq_nonneg4 (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have ht : ‖1 - e k w₀‖ ^ 2 = 0 := by
        have := sum_norm_sq_nonneg4 (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have hpk : R.p w₀ = ξ k := by
        have := norm_sq_le_sum_norm_sq6 (R.p w₀ - ξ k)
        rw [ha] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (R.p w₀ - ξ k)]))
      have hEOne : e k w₀ = 1 := by
        have : ‖1 - e k w₀‖ = 0 := by simpa using ht
        exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
      exact hk (hdisj j k w₀ hw₀ h1 ⟨hwMem4, hpk⟩ hEOne).symm
  have hEventRatio : ∀ᶠ w in 𝓝[R.Ω] w₀, ∀ k, k ≠ j → normalizedSquaredDistance R (ξ k) (e k) w₀ / 2 < normalizedSquaredDistance R (ξ k) (e k) w := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hk : k = j
    · exact Filter.Eventually.of_forall fun w h => absurd hk h
    · have hc := (continuousOn_distance_ratio hS hR (ξ k) (he k)).continuousWithinAt hwMem4
      filter_upwards [hc.eventually_const_lt (half_lt_self (hRatioPos k hk))] with w hw using fun _ => hw
  have hden : ContinuousWithinAt (fun w => 1 + normSq2 (R.p w) + ‖1 - e j w‖ ^ 2) R.Ω w₀ :=
    ((continuousOn_const.add (continuous_sum_norm_sq.comp_continuousOn hp)).add
      (((continuousOn_const.sub (hEdgeSpec _ (he j))).norm).pow 2)).continuousWithinAt hwMem4
  obtain ⟨M, hMDef⟩ : ∃ M : ℝ, M = 1 + normSq2 (R.p w₀) + ‖1 - e j w₀‖ ^ 2 + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by have := normalized_distance_denominator_pos R (e j) w₀; rw [hMDef]; linarith
  have hEventuallyBound4 : ∀ᶠ w in 𝓝[R.Ω] w₀, 1 + normSq2 (R.p w) + ‖1 - e j w‖ ^ 2 < M := by
    rw [hMDef]; exact hden.eventually_lt_const (lt_add_one _)
  have hEventL : ∀ᶠ w in 𝓝[R.Ω] w₀, L w₀ - 1 < L w :=
    (hL.continuousWithinAt hwMem4).eventually_const_lt (sub_one_lt (L w₀))
  obtain ⟨E, hEDef⟩ : ∃ E : ℝ, E = Real.exp (L w₀ - 1) := ⟨_, rfl⟩
  obtain ⟨B, hBDef⟩ : ∃ B : ℝ, B = ∏ k ∈ Finset.univ.erase j, (normalizedSquaredDistance R (ξ k) (e k) w₀ / 2) ^ μ := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [hBDef]; exact Finset.prod_pos fun k hk => pow_pos (half_pos (hRatioPos k (Finset.ne_of_mem_erase hk))) μ
  have hE : 0 < E := by rw [hEDef]; exact Real.exp_pos _
  refine ⟨hTFirst ^ 2 * M ^ μ / (E * B), ?_⟩
  filter_upwards [hTSecond, hEventRatio, hEventuallyBound4, hEventL] with w hfv hw hD hLogLt3
  rw [hwImage] at hfv
  obtain ⟨q, hqDef⟩ : ∃ q : ℝ, q = normalizedSquaredDistance R (ξ j) (e j) w := ⟨_, rfl⟩
  have hqNonneg : 0 ≤ q := hqDef ▸ boundary_error_nonneg R (ξ j) (e j) w
  have hf2 : ‖f w‖ ^ 2 ≤ hTFirst ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by
    have := pow_le_pow_left₀ (norm_nonneg _) hfv 2
    calc ‖f w‖ ^ 2 ≤ (hTFirst * ‖R.p w - ξ j‖ ^ μ) ^ 2 := this
      _ = hTFirst ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by ring
  have hnq : ‖R.p w - ξ j‖ ^ 2 ≤ M * q := by
    have hqEq : q * (1 + normSq2 (R.p w) + ‖1 - e j w‖ ^ 2) = normSq2 (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
      rw [hqDef, normalizedSquaredDistance]; field_simp [(normalized_distance_denominator_pos R (e j) w).ne']
    calc ‖R.p w - ξ j‖ ^ 2 ≤ normSq2 (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
          have := norm_sq_le_sum_norm_sq6 (R.p w - ξ j); have := sq_nonneg ‖1 - e j w‖; linarith
      _ = q * (1 + normSq2 (R.p w) + ‖1 - e j w‖ ^ 2) := hqEq.symm
      _ ≤ q * M := mul_le_mul_of_nonneg_left hD.le hqNonneg
      _ = M * q := mul_comm _ _
  have hProdLower2 : q ^ μ * B ≤ ∏ k, normalizedSquaredDistance R (ξ k) (e k) w ^ μ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hqDef, hBDef]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hqDef ▸ hqNonneg) μ)
    exact Finset.prod_le_prod₀ (fun k _ => pow_nonneg (half_pos (hRatioPos k (Finset.ne_of_mem_erase ‹_›))).le μ)
      fun k hk => pow_le_pow_left₀ (half_pos (hRatioPos k (Finset.ne_of_mem_erase hk))).le
        (hw k (Finset.ne_of_mem_erase hk)).le μ
  have hELeExp : E ≤ Real.exp (L w) := by rw [hEDef]; exact Real.exp_le_exp.2 hLogLt3.le
  have hP : E * (q ^ μ * B) ≤ Real.exp (L w) * ∏ k, normalizedSquaredDistance R (ξ k) (e k) w ^ μ :=
    mul_le_mul hELeExp hProdLower2 (by positivity) (Real.exp_pos _).le
  have hK : 0 ≤ hTFirst ^ 2 * M ^ μ / (E * B) := by positivity
  calc ‖f w‖ ^ 2 ≤ hTFirst ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := hf2
    _ ≤ hTFirst ^ 2 * (M * q) ^ μ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnq μ) (sq_nonneg _)
    _ = hTFirst ^ 2 * M ^ μ / (E * B) * (E * (q ^ μ * B)) := by
        rw [mul_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hP hK

theorem global_weighted_vanishing_bound (hS : BranchedDomainBasicProperties) {N r : ℕ} {Y : Type} [TopologicalSpace Y] {R : BranchedDomain Y N}
    (hR : R.IsFiniteCover) (ξ : Fin r → ComplexVec N) (e : Fin r → Y → ℂ) (hξ : ∀ j, MvPolynomial.eval (ξ j) R.Δ ≠ 0)
    (he : ∀ j, R.IsRegularAlong (e j)) (hPairZeroOne : ∀ j, ∀ w ∈ R.stableLead (ξ j), e j w = 0 ∨ e j w = 1)
    (hdisj : ∀ j k w, w ∈ R.stableLead (ξ j) → e j w = 1 → w ∈ R.stableLead (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} {C₀ : ℝ}
    (hf : ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w)) (μ : ℕ)
    (hWitness : ∀ j, ∀ w ∈ R.stableLead (ξ j), e j w = 1 → R.VanishesAt2 f w μ) :
    ∃ C : ℝ, ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C * (Real.exp (L w) *
      ∏ j, ((normSq2 (R.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + normSq2 (R.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
  classical
  have hloc : ∀ j w₀, w₀ ∈ R.stableLead (ξ j) ∧ e j w₀ = 1 → ∃ K : ℝ, ∃ V ∈ 𝓝[R.Ω] w₀, ∀ w ∈ V,
      ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, normalizedSquaredDistance R (ξ k) (e k) w ^ μ) := by
    rintro j w₀ ⟨hw₀, h1⟩
    obtain ⟨K, hK⟩ := local_weighted_vanishing_bound hS hR ξ e he hdisj hL μ hw₀ h1 (hWitness j w₀ hw₀ h1)
    exact ⟨K, _, hK, fun w hw => hw⟩
  choose! K V hV hKV using hloc
  have hcov : ∀ j, ∃ c > 0, ∀ w ∈ R.Ω, c ≤ normalizedSquaredDistance R (ξ j) (e j) w ∨
      ∃ w₀ ∈ R.stableLead (ξ j), e j w₀ = 1 ∧ w ∈ V j w₀ := fun j =>
    ratio_bounded_below_off_nbhds hS hR (hξ j) (he j) (hPairZeroOne j) (V j) fun w₀ h1 h2 => hV j w₀ ⟨h1, h2⟩
  choose c hc0 hc using hcov
  have hfin : (⋃ j, K j '' R.stableLead (ξ j)).Finite := Set.finite_iUnion fun j => (hR.2.2.2 (ξ j)).image _
  obtain ⟨Kmax, hKmax⟩ := hfin.bddAbove
  set cc := ∏ j, c j ^ μ
  have hcc : 0 < cc := Finset.prod_pos fun j _ => pow_pos (hc0 j) μ
  refine ⟨max (max C₀ 0 / cc) (max Kmax 0), fun w hw => ?_⟩
  change ‖f w‖ ^ 2 ≤ _ * (Real.exp (L w) * ∏ j, normalizedSquaredDistance R (ξ j) (e j) w ^ μ)
  have hProdNonneg : 0 ≤ Real.exp (L w) * ∏ j, normalizedSquaredDistance R (ξ j) (e j) w ^ μ :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => pow_nonneg (boundary_error_nonneg _ _ _ _) μ)
  by_cases imported_bound_spec : ∀ j, c j ≤ normalizedSquaredDistance R (ξ j) (e j) w
  · have hProdLower2 : cc ≤ ∏ j, normalizedSquaredDistance R (ξ j) (e j) w ^ μ :=
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hc0 j).le μ) fun j _ => pow_le_pow_left₀ (hc0 j).le (imported_bound_spec j) μ
    have hELeExp : Real.exp (L w) ≤ (Real.exp (L w) * ∏ j, normalizedSquaredDistance R (ξ j) (e j) w ^ μ) / cc := by
      rw [le_div_iff₀ hcc]; exact mul_le_mul_of_nonneg_left hProdLower2 (Real.exp_pos _).le
    calc ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w) := hf w hw
      _ ≤ max C₀ 0 * Real.exp (L w) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max C₀ 0 * ((Real.exp (L w) * ∏ j, normalizedSquaredDistance R (ξ j) (e j) w ^ μ) / cc) :=
          mul_le_mul_of_nonneg_left hELeExp (le_max_right _ _)
      _ = max C₀ 0 / cc * (Real.exp (L w) * ∏ j, normalizedSquaredDistance R (ξ j) (e j) w ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hProdNonneg
  · rw [not_forall] at imported_bound_spec
    obtain ⟨j, hj⟩ := imported_bound_spec
    rcases hc j w hw with h | ⟨w₀, hw₀, h1, hwV⟩
    · exact absurd h hj
    · calc ‖f w‖ ^ 2 ≤ K j w₀ * (Real.exp (L w) * ∏ k, normalizedSquaredDistance R (ξ k) (e k) w ^ μ) := hKV j w₀ ⟨hw₀, h1⟩ w hwV
        _ ≤ max Kmax 0 * (Real.exp (L w) * ∏ k, normalizedSquaredDistance R (ξ k) (e k) w ^ μ) :=
            mul_le_mul_of_nonneg_right ((hKmax (mem_iUnion.2 ⟨j, mem_image_of_mem _ hw₀⟩)).trans
              (le_max_left _ _)) hProdNonneg
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hProdNonneg

end ArithmeticCore.MilnorWood2.Core.WeightedVanishingBound
