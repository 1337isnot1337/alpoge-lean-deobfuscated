/- Reading edition
Bounds the boosted radius eventually by 2 + ε. Under positive homogeneity, admissibility, Gaussian
limits, positive quantile norm, ε > 0 and 0 < δ ≤ 1, obtains eventual lower bounds p < (1 −
tail)^(1+ε) for the basis pairing and upper bounds p > exp(yb) for the shifted pairing (y ≥ 0).
-/

module

public import P.Auxiliary.I.InsertionCompatibilityBounds
public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimits
import P.Auxiliary.B.BoostedConfigurationValueBounds

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open BoostedLimit

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {b ε δ : ℝ}

private theorem scaled_threshold_score_zero (hF : F.PositivelyHomogeneous) (hδ : 0 ≤ δ) (Ξ j : ℕ) : ((boostedConfig F I x b ε Ξ j).scaleGeometryAndWeights δ).evalAtBasis F = 0 := by
  rw [self_value_scale_eq_mul F hF hδ, boosted_config_eq_selection_up, self_value_up_eq_add, add_neg_cancel, mul_zero]

private theorem threshold_pair_tensor_ne_zero {Ξ j : ℕ} [Nonempty (BalancedWord I j)] {u : WeightedTensorFamily (BalancedWord I j)} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (pair2 s ((boostedConfig F I x b ε Ξ j).scaleGeometryAndWeights δ) u).T ≠ 0 := by
  have h := insertion_pair_tensor_ne_zero (scaledCanonicalConfig I x ε Ξ j) (stackCount (quantileNorm I x) b Ξ) (δ := 1) (h := ε) (exists_canonical_config_T_ne_zero x) hu s
  rw [boosted_config_eq_selection_up]
  exact h

private theorem threshold_pair_score_le_unit (hF : F.PositivelyHomogeneous) (hδ : 0 ≤ δ) {Ξ j : ℕ} [Nonempty (BalancedWord I j)] (s a : ℝ) :
    (pair2 s ((boostedConfig F I x b ε Ξ j).scaleGeometryAndWeights δ) ((canonicalConfig I j x).scaleGeometryAndWeights a)).eval3 F ≤
      (pair2 s (WeightedTensorFamily.basis2 _) ((canonicalConfig I j x).scaleGeometryAndWeights a)).eval3 F := by
  have h := pair_value_le_base_add_self F s (τ := (boostedConfig F I x b ε Ξ j).scaleGeometryAndWeights δ) (u := (canonicalConfig I j x).scaleGeometryAndWeights a)
    (threshold_pair_tensor_ne_zero (exists_canonical_config_T_ne_zero x) s) (exists_canonical_config_T_ne_zero x) (threshold_pair_tensor_ne_zero exists_identity_tensor_ne_zero 0)
  rwa [scaled_threshold_score_zero hF hδ, add_zero] at h

theorem scaled_threshold_score_zero_of_card (hF : F.PositivelyHomogeneous) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((boostedConfig F I x b ε Ξ j).scaleGeometryAndWeights δ).evalAtBasis F = 0 := scaled_threshold_score_zero hF hδ Ξ j

theorem eventually_threshold_radius_le (hε : 0 ≤ ε) (Ξ : ℕ) : ∀ᶠ j in atTop, (boostedConfig F I x b ε Ξ j).radius2 ≤ 2 + ε := by
  filter_upwards [(tendsto_scaled_canonical_radius_zero I x (a := (1 + ε) * Ξ) (by positivity)).eventually_le_const one_pos,
    eventually_ge_atTop #I] with j h1 h2
  have := BalancedWord.nonempty_of_card_le2 h2
  have h3 := insertion_radius_le (scaledCanonicalConfig I x ε Ξ j) (stackCount (quantileNorm I x) b Ξ) zero_le_one hε
  rw [boosted_config_eq_selection_up]
  exact h3.trans (by linarith)

private theorem threshold_pair_score_le_scaled (hF : F.PositivelyHomogeneous) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ} [Nonempty (BalancedWord I j)] :
    (pair2 1 (boostedConfig F I x b ε Ξ j) (WeightedTensorFamily.basis2 _)).eval3 F ≤
      (pair2 1 ((boostedConfig F I x b ε Ξ j).scaleGeometryAndWeights δ) (WeightedTensorFamily.basis2 _)).eval3 F := by
  have conv := pair_value_convex_in_scale F (threshold_pair_tensor_ne_zero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (exists_identity_tensor_ne_zero (A := BalancedWord I j)) 0) 0 1 δ δ ⟨hδ.1.le, hδ.2⟩
  have sc := pair_scale_value_eq_mul F hF 1 hδ.1.le (boostedConfig F I x b ε Ξ j) (WeightedTensorFamily.basis2 _)
  have h0 : (pair2 0 ((boostedConfig F I x b ε Ξ j).scaleGeometryAndWeights δ) (WeightedTensorFamily.basis2 _)).eval3 F = 0 := scaled_threshold_score_zero hF hδ.1.le Ξ j
  simp only [scale_base_eq_base, mul_zero, zero_add] at conv sc
  rw [sc, h0, mul_zero, zero_add] at conv
  exact le_of_mul_le_mul_left conv hδ.1

theorem eventually_gaussian_lower_bound (hF : F.PositivelyHomogeneous) (hx : IsAdmissible I x) (hσ : 0 < quantileNorm I x) (hWitness : GaussianMomentLimits F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ} (hp : p < (1 - gaussianTail (quantileNorm I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ), p ≤ (pair2 1 ((boostedConfig F I x b ε Ξ j).scaleGeometryAndWeights δ) (WeightedTensorFamily.basis2 _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun _ => .of_forall fun _ => hp0.trans (WeightedTensor.ex_nonneg F _ _)
  have hl : 0 < 1 + ε := by positivity
  have hΦ := sub_pos.2 (gaussian_tail_prob_lt_one hσ b)
  have hLogDivLt : Real.log p / (1 + ε) < Real.log (1 - gaussianTail (quantileNorm I x) b) := by
    rw [div_lt_iff₀' hl, ← Real.log_rpow hΦ]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, hLogDivLtT, hTLtUpper⟩ := exists_between hLogDivLt
  have hm : Real.log p < (1 + ε) * Real.log (Real.exp t) := by rwa [Real.log_exp, ← div_lt_iff₀' hl]
  filter_upwards [eventually_boosted_pair_value_ge hF hx.1.1 hσ hWitness hε (Real.exp_pos t) ((Real.lt_log_iff_exp_lt hΦ).1 hTLtUpper) hm] with Ξ hEventualLower
  filter_upwards [hEventualLower, eventually_nonempty_balanced_words I] with j h1 h2
  rw [ex_eq_exp_value F (threshold_pair_tensor_ne_zero exists_identity_tensor_ne_zero 1), div_one, ← Real.log_le_iff_le_exp hp0]
  exact h1.trans (threshold_pair_score_le_scaled hF hδ)

private theorem eventually_threshold_pair_score_le (hF : F.PositivelyHomogeneous) (hx : x.IsFinitelyAdapted) (hσ : 0 < quantileNorm I x) (hWitness : GaussianMomentLimits F I x) (hε : 0 < ε)
    (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) : ∀ᶠ Ξ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ),
      (pair2 δ ((boostedConfig F I x b ε Ξ j).scaleGeometryAndWeights δ) ((canonicalConfig I j x).scaleGeometryAndWeights y)).eval3 F ≤ m := by
  obtain ⟨C, hC⟩ := exists_boosted_scaled_value_upper_bound (b := b) hF hx hσ hWitness hε
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hLogDivTendsto := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hEventuallyLt := (((hLogDivTendsto.add (hinv.const_mul (C / ε))).const_add b).const_mul y).eventually_lt_const
    (u := m) (by simpa using hm)
  have hEventuallyGeY := (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hδ hε)).eventually_ge_atTop y
  filter_upwards [hC, hEventuallyLt, hEventuallyGeY, eventually_gt_atTop 0] with Ξ h1 h2 h3 h4
  have hpos : 0 < δ * ε * Ξ := by positivity
  set θ := y / (δ * ε * Ξ) with hθ
  have hThetaMem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hpos).2 h3⟩
  have hlim := ((tendsto_scaled_pair_value_gaussian hF hx hWitness hδ le_rfl).const_mul (1 - θ)).add_const
    (θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)))
  have hThetaMulEq : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) = y * (b + (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) := by
    rw [hθ]
    field_simp
    ring
  filter_upwards [h1, eventually_nonempty_balanced_words I, hlim.eventually_lt_const (u := m) (by simpa [hThetaMulEq] using h2)]
    with j h5 h6 h7
  have conv := pair_value_convex_in_scale F (threshold_pair_tensor_ne_zero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (exists_canonical_config_T_ne_zero (I := I) (j := j) x) 0) δ δ (δ * 0) (δ * (ε * Ξ)) hThetaMem
  have hs : (1 - θ) * δ + θ * δ = δ := by ring
  have ha : (1 - θ) * (δ * 0) + θ * (δ * (ε * Ξ)) = y := by
    rw [hθ]
    field_simp
    ring
  have sc := pair_scale_value_eq_mul F hF 1 hδ.le (boostedConfig F I x b ε Ξ j) ((canonicalConfig I j x).scaleGeometryAndWeights (ε * Ξ))
  rw [mul_one, scale_scale] at sc
  rw [hs, ha, sc] at conv
  have low := mul_le_mul_of_nonneg_left
    (threshold_pair_score_le_unit (I := I) (x := x) (b := b) (ε := ε) (Ξ := Ξ) (j := j) hF hδ.le δ (δ * 0)) (sub_nonneg.2 hThetaMem.2)
  have high := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hδ.le) hThetaMem.1
  linarith

theorem eventually_threshold_pair_ex_le (hF : F.PositivelyHomogeneous) (hx : IsAdmissible I x) (hσ : 0 < quantileNorm I x) (hWitness : GaussianMomentLimits F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ} (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ),
      (pair2 1 ((boostedConfig F I x b ε Ξ j).scaleGeometryAndWeights δ) (canonicalConfig I j (scaleOrTop x y))).ex F 1 ≤ p := by
  have hp0 := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, hMLtLogP⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * quantileNorm I x ^ 2 / 2 / δ + 1 with hK
  have hcont : Tendsto (fun θ : ℝ => (1 - θ) * m + θ * K) (𝓝[>] 0) (𝓝 ((1 - 0) * m + 0 * K)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, hConvexLtLogP, hθ⟩ := ((hcont.eventually_lt_const (u := Real.log p) (by simpa using hMLtLogP)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ with hS
  have hDeltaLeS : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 := hδ.1.trans_le hDeltaLeS
  have hGaussianLimAtS := tendsto_scaled_pair_value_gaussian hF hx.1.1 hWitness hS0 (div_nonneg hy0 hS0.le)
  rw [mul_div_cancel₀ _ hS0.ne'] at hGaussianLimAtS
  have hlt : S * ((y / S) ^ 2 * quantileNorm I x ^ 2 / 2) < K := by
    have h1 : S * ((y / S) ^ 2 * quantileNorm I x ^ 2 / 2) = y ^ 2 * quantileNorm I x ^ 2 / 2 / S := by field_simp
    have h2 := div_le_div_of_nonneg_left (a := y ^ 2 * quantileNorm I x ^ 2 / 2) (by positivity) hδ.1 hDeltaLeS
    linarith
  filter_upwards [eventually_threshold_pair_score_le hF hx.1.1 hσ hWitness hε hδ.1 hy0 hm1] with Ξ hEventualUpper
  filter_upwards [hEventualUpper, eventually_nonempty_balanced_words I, hGaussianLimAtS.eventually_lt_const hlt] with j h1 h2 h3
  have conv := pair_value_convex_in_scale F (threshold_pair_tensor_ne_zero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (exists_canonical_config_T_ne_zero (I := I) (j := j) x) 0) δ S y y ⟨hθ.1.le, hθ.2⟩
  have hs : (1 - θ) * δ + θ * S = 1 := by
    rw [hS, mul_add, mul_div_cancel₀ _ hθ.1.ne']
    ring
  have ha : (1 - θ) * y + θ * y = y := by ring
  rw [hs, ha] at conv
  have hOneSubThetaMulLe := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ.2)
  have hThetaMulLe := mul_le_mul_of_nonneg_left ((threshold_pair_score_le_unit (b := b) (ε := ε) (Ξ := Ξ) hF hδ.1.le S y).trans h3.le) hθ.1.le
  refine (WeightedTensor.Reaches.ex_le F (pair_mono (WeightedTensorFamily.Reaches.refl2 _) (approx_scaled_path_eqv hx.1.1 hy0).1) one_pos).trans ?_
  rw [ex_eq_exp_value F (threshold_pair_tensor_ne_zero (by exact exists_canonical_config_T_ne_zero x) 1), div_one, ← Real.le_log_iff_exp_le hp0]
  linarith

end AuxiliaryTheory.PlanarValuation
