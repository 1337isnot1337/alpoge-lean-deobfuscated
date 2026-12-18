/- Reading edition
Builds Poincaré type series over congruence subgroups, proves convergence and uniform
approximation of polynomial growth functions near a point, and derives an equivariant
matrix form.
-/

import P.PureShimura.G.GramFactorContinuityAndBounds
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.SpecialSubvarieties.P.ParameterSetPoincareConvergence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.P
open Matrix Complex Filter Topology HermitianTransfer.B HermitianTransfer.FrameCompactness Siegel4.HasPermutationExpansion
open PureShimura2.N (isAutomorphismMatrix movesTo BoundedFrobeniusPrime domainAutomorphismProperties)
open PureShimura2.Lie (Comparison2)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange PeriodCoordinateTopology)
variable {D : Datum2} {y y₁ : Vec2 D.n ℝ} {M : ℕ}

theorem hasSum_congr2 {ι α : Type} [AddCommMonoid α] [TopologicalSpace α] {f g : ι → α} {a : α} (h : HasSum f a)
    (e : ∀ i, g i = f i) : HasSum g a := (funext e : g = f) ▸ h
theorem integral_cast_isAutomorphism {γ : IntGL D.n} (h : IsAut2 D.L D.y₀ γ) : isAutomorphismMatrix D (hgZero2 ℝ γ) := ⟨isUnit_det_of_right_inverse (cast_integral_matrix_inv_products γ).1, cast_matrix_intertwines_ad h⟩
theorem exists_entry_bound_of_automorph (hc : Comparison2) : ∃ C, 0 ≤ C ∧ ∀ γ, IsAut2 D.L D.y₀ γ → ∀ y ∈ D.X, ∀ i j,
    |(γ.1 i j : ℝ)| ≤ C * ((1 + ‖y‖) * (1 + ‖act2 γ y‖)) := by
  obtain ⟨C, h⟩ := exists_entry_bound_by_orbit (D := D)
  refine ⟨D.n * (C * C), mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg C), fun γ a y hy i j => ?_⟩
  obtain ⟨Y, -, b, rfl⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y hy
  generalize NormedSpace.exp (ad D.L ℝ Y) = e at b
  have u := (isUnit_iff_isUnit_det e).1 b.1
  have h1 := h (hgZero2 ℝ γ * e) ⟨by rw [det_mul]; exact (integral_cast_isAutomorphism a).1.mul u, L.harm.mul (cast_matrix_intertwines_ad a) b.2⟩ i
  rw [← mulVec_mulVec] at h1
  refine (congrArg (fun A : SquareMatrix D.n ℝ => |A i j|) (mul_nonsing_inv_cancel_right e (hgZero2 ℝ γ) u).symm).trans_le ?_
  beta_reduce
  rw [mul_apply]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (abs_mul _ _).trans_le
      (mul_le_mul (h1 k).1 (h e ⟨u, b.2⟩ k j).2 (abs_nonneg _) ((abs_nonneg _).trans (h1 k).1))).trans_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, act2]
  ring

theorem linear_combination_not_torsion (lv : F.CanonicalHeights2) (h3 : 3 ∣ M) (hy : y ∈ D.X) (γ : D.level2 M) (e : act2 γ.1 y = y) : γ = 1 := by
  have a := twisted_killing_transpose_conj (integral_cast_isAutomorphism (((lv D M).1 _).1 γ.2).1) y
  choose T hT using fun i j => (Int.natCast_dvd_natCast.2 h3).trans ((((lv D M).1 _).1 γ⁻¹.2).2 i j)
  have b : hgZero2 ℝ γ.1⁻¹ = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT i j))
    refine this.trans ?_
    simp [one_apply]
  rw [show hgZero2 ℝ γ.1 *ᵥ y = y from e, inv_eq_right_inv (cast_integral_matrix_inv_products γ.1).1, b] at a
  have z := eq_zero_of_unipotent_finite_order (point2 hy).2 (of T) a.symm
  exact inv_eq_one.1 (Subtype.ext (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    (hT i j).trans (mul_eq_zero_of_right _ (congrFun (congrFun z i) j))))))

theorem tsum_mem_polynomialGrowth (c : ThetaCoordinateChange D) {ι : Type} {F : ι → Vec2 D.n ℝ → ℂ} (h : ∀ i, D.IsHolomorphicAtIdentity (F i)) {u : ι → ℝ} (hu : Summable u) {q : ℕ}
    (b : ∀ i, 0 ≤ u i ∧ ∀ y ∈ D.X, ‖F i y‖ ≤ u i * (1 + ‖y‖) ^ q) :
    (fun y => ∑' i, F i y) ∈ D.polynomialGrowthFunctions ∧ ∀ y ∈ D.X, Summable fun i => F i y := by
  classical
  refine ⟨⟨holomorphic_of_tendstoUniformlyOn_compact c (l := atTop) (holomorphic_sum h) fun K hKFirst hKSecond => ?_, _, q, fun y hy =>
    tsum_of_norm_bounded (hu.hasSum.mul_right _) fun i => (b i).2 y hy⟩,
    fun y hy => .of_norm_bounded (hu.mul_right _) fun i => (b i).2 y hy⟩
  obtain ⟨R, hR⟩ := hKSecond.isBounded.exists_norm_le
  exact tendstoUniformlyOn_tsum (hu.mul_right ((1 + R) ^ q)) fun i y hy => ((b i).2 y (hKFirst hy)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hR y hy)) q) (b i).1)

theorem continuousOn_blockMinGram (ch : BoundedFrobeniusPrime) : ContinuousOn (blockMinGram D) D.X :=
  ((((continuous_liftToGenericFiber _).comp ((continuous_degree2.comp e2_mulVec_basepoint).matrix_mul e2_mulVec_basepoint)).matrix_det.norm).comp_continuousOn ((ch D).1 _ base_point_mem_domain).1).congr
    fun y _ => blockMinGram_eq y

variable (M y₁) in
def automorphyFactor6 (γ : D.level2 M) (y : Vec2 D.n ℝ) : ℂ := D.idx5 (tensor2 D y₁ * domainActionMatrix D γ.1) y / D.idx5 (tensor2 D y₁) y
def segmentProfile (h : y₁ ∈ D.X) (y : Vec2 D.n ℝ) : ℝ := √(blockMinGram (channelSide h) y)
theorem segmentProfile_nonneg (h : y₁ ∈ D.X) (y : Vec2 D.n ℝ) : 0 ≤ segmentProfile h y := Real.sqrt_nonneg _
theorem tsum_div_pow_mul_eq (H : D.level2 M → ℂ) (k : ℕ) : (∑' γ, H γ / D.idx5 (tensor2 D y₁ * domainActionMatrix D γ.1) y ^ k) * D.idx5 (tensor2 D y₁) y ^ k =
    ∑' γ, H γ / automorphyFactor6 y₁ M γ y ^ k := by
  simp only [← tsum_mul_right, automorphyFactor6, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]

structure PointCountHypotheses : Prop where
  cn : ProjectiveThetaImageInvariance
  ch : BoundedFrobeniusPrime
  idealUnit : domainAutomorphismProperties
  hc : Comparison2
  height_bound_of_offdiag : PeriodCoordinateTopology
  lv : F.CanonicalHeights2
variable (H : PointCountHypotheses) (h₁ : y₁ ∈ D.X)
include H
theorem PointCountHypotheses.isAut_unipotent_real (γ : D.level2 M) : IsAut2 D.L D.y₀ γ.1 := (((H.lv D M).1 _).1 γ.2).1
theorem sq_matrixPointMap_segment_eq (hy : y ∈ D.X) : (‖D.idx5 (tensor2 D y₁) y‖ * segmentProfile h₁ y) ^ 2 = blockMinGram D y * blockMinGram D y₁ := by
  rw [mul_pow, segmentProfile, Real.sq_sqrt (show 0 ≤ blockMinGram (channelSide h₁) y from norm_nonneg _), mul_comm, mul_comm (blockMinGram D y)]
  exact nsmul_eq_zero_of_mem_kernel H.ch H.idealUnit h₁ hy
include h₁
theorem matrixPointMap_tensor_ne_zero (hy : y ∈ D.X) : D.idx5 (tensor2 D y₁) y ≠ 0 := fun z =>
  (mul_pos (blockMinGram_pos2 H.ch H.idealUnit hy) (blockMinGram_pos2 H.ch H.idealUnit h₁)).ne' (by rw [← sq_matrixPointMap_segment_eq H h₁ hy, z]; simp)
theorem segmentProfile_lt_one (hy : y ∈ D.X) (ne : y ≠ y₁) : segmentProfile h₁ y < 1 := by
  have := (H.cn D).2.2.2.1 y₁ h₁ y hy ne.symm
  rw [← nsmul_eq_zero_of_mem_kernel H.ch H.idealUnit h₁ hy, mul_lt_iff_lt_one_left (pow_pos (norm_pos_iff.2 (matrixPointMap_tensor_ne_zero H h₁ hy)) 2)] at this
  exact (Real.sqrt_lt' one_pos).2 (this.trans_eq (one_pow 2).symm)
theorem sub_ceilDiv_eq_zero : segmentProfile h₁ y₁ = 1 := Real.sqrt_eq_one.2 (mul_right_cancel₀ (pow_ne_zero 2 (blockMinGram_pos2 H.ch H.idealUnit h₁).ne')
  ((nsmul_eq_zero_of_mem_kernel H.ch H.idealUnit h₁ h₁).trans (by ring)))

theorem discriminant_estimates_le_bound : transformedPolynomial2 D.X (fun γ : D.level2 M => act2 γ.1) (automorphyFactor6 y₁ M) (segmentProfile h₁) fun y => 1 + ‖y‖ where
  mem γ y hy := arithmeticAction_mem_of_terms (H.isAut_unipotent_real γ) hy
  one y _ := arithmeticAction_one_apply y
  mul γ δ y hy := ⟨arithmeticAction_mul_apply _ _ y, by
    have := matrixPointMap_tensor_ne_zero H h₁ (arithmeticAction_mem_of_terms (H.isAut_unipotent_real δ) hy)
    rw [automorphyFactor6, automorphyFactor6, automorphyFactor6, Subgroup.coe_mul, action_mul6, ← mul_assoc, (finite_coord_valuations_below_one H.cn (H.isAut_unipotent_real δ) hy).2.1, (finite_coord_valuations_below_one H.cn (H.isAut_unipotent_real δ) hy).2.1 (tensor2 D y₁)]
    field_simp⟩
  wittVariables γ y hy := by
    have a := norm_pos_iff.2 (matrixPointMap_tensor_ne_zero H h₁ hy)
    rw [automorphyFactor6, (finite_coord_valuations_below_one H.cn (H.isAut_unipotent_real γ) hy).2.1, norm_div, norm_mul, div_mul_eq_mul_div, div_eq_iff a.ne', mul_right_comm]
    refine (sq_eq_sq₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (segmentProfile_nonneg h₁ _)) (norm_nonneg _))
      (mul_nonneg (segmentProfile_nonneg h₁ _) (norm_nonneg _))).1 ?_
    rw [mul_pow, sq_matrixPointMap_segment_eq H h₁ (arithmeticAction_mem_of_terms (H.isAut_unipotent_real γ) hy), mul_comm (segmentProfile h₁ y), sq_matrixPointMap_segment_eq H h₁ hy, ← (finite_coord_valuations_below_one H.cn (H.isAut_unipotent_real γ) hy).2.2,
      mul_right_comm]
  pos y hy := ⟨Real.sqrt_pos.2 (blockMinGram_pos2 (D := channelSide h₁) H.ch H.idealUnit ((rebased_domain_eq h₁).ge hy)), one_le_one_add_norm3 y⟩
  dec := by
    obtain ⟨C, c, h, -⟩ := (H.cn (channelSide h₁)).2.2.2.2
    refine ⟨1 + C, 2, two_pos, fun y hy => ?_⟩
    obtain ⟨a, b, d, -⟩ := h y ((rebased_domain_eq h₁).ge hy)
    rw [segmentProfile, Real.sq_sqrt a.le]
    linarith
  sum := by
    obtain ⟨C, C0, h⟩ := exists_entry_bound_of_automorph (D := D) H.hc
    have n := fun γ : D.level2 M => Finset.sum_nonneg (s := Finset.univ)
      fun (p : Fin D.n × Fin D.n) _ => abs_nonneg (γ.1.1 p.1 p.2 : ℝ)
    obtain ⟨m, s⟩ := summable_inv_pow_of_poly_bound (fun (γ : D.level2 M) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j))))
      (fun γ => 1 + ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)|) 1 1 (fun γ => le_add_of_nonneg_right (n γ)) fun γ p => by
        rw [one_mul, pow_one]
        exact (Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
    refine ⟨m, _, s.mul_left ((1 + (Finset.univ : Finset (Fin D.n × Fin D.n)).card * C) ^ m), fun γ y hy => ?_⟩
    have a := Finset.sum_le_card_nsmul Finset.univ _ _ fun (p : Fin D.n × Fin D.n) _ => h _ (H.isAut_unipotent_real γ) y hy p.1 p.2
    have b := one_le_mul_of_one_le_of_one_le (one_le_one_add_norm3 y) (one_le_one_add_norm3 (act2 γ.1 y))
    have := n γ
    rw [nsmul_eq_mul] at a
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith

theorem tensorEval (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ F : D.level2 M → Vec2 D.n ℝ → ℂ, (∀ γ, D.IsHolomorphicAtIdentity (F γ)) →
    (∃ (C : ℝ) (p : ℕ), ∀ γ, ∀ y ∈ D.X, ‖F γ y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖act2 γ.1 y‖)) ^ p) →
    (∀ᶠ k in atTop, (fun y => ∑' γ, F γ y / D.idx5 (tensor2 D y₁ * domainActionMatrix D γ.1) y ^ k) ∈ D.polynomialGrowthFunctions ∧
      ∀ y ∈ D.X, Summable fun γ => F γ y / D.idx5 (tensor2 D y₁ * domainActionMatrix D γ.1) y ^ k) ∧
    TendstoUniformlyOn (fun k y => (∑' γ, F γ y / D.idx5 (tensor2 D y₁ * domainActionMatrix D γ.1) y ^ k) * D.idx5 (tensor2 D y₁) y ^ k) (F 1) atTop O := by
  have K := discriminant_estimates_le_bound (M := M) H h₁
  have cm : ContinuousOn (segmentProfile h₁) D.X := ((continuousOn_blockMinGram (D := channelSide h₁) H.ch).mono (rebased_domain_eq h₁).ge).sqrt
  obtain ⟨r, hRPos, r1, o⟩ := K.controlled_approx_of_same_point (l := 𝓝[D.X] y₁) (x := y₁) (eventually_mem_nhdsWithin.and
    ((continuous_const.add continuous_norm).continuousWithinAt.eventually_le_const (lt_add_one _)))
    (sub_ceilDiv_eq_zero H h₁ ▸ cm y₁ h₁) (fun γ => (cm.comp (continuous_const.matrix_mulVec continuous_id).continuousOn (K.mem γ)) y₁ h₁)
    fun γ e => segmentProfile_lt_one H h₁ (K.mem γ y₁ h₁) fun z => e (linear_combination_not_torsion H.lv h3 h₁ γ z)
  refine ⟨_, o, fun F hF b => ⟨?_, by simp only [tsum_div_pow_mul_eq]; exact K.tendstoUniformlyOn_series b hRPos r1 fun _ h => h⟩⟩
  obtain ⟨c, -⟩ := H.height_bound_of_offdiag D
  obtain ⟨C, n, h, -⟩ := (H.cn D).2.2.2.2
  have g1 := (h y₁ h₁).1
  filter_upwards [K.eventually_summable_majorant b] with k ⟨u, q, hu, e⟩
  refine tsum_mem_polynomialGrowth c (fun γ => holomorphic_div_pow (hF γ) (matrixPointMap_mem_polyGrowth H.cn _).1 (fun y hy => (div_ne_zero_iff.1 (K.automorphyFactor_ne_zero γ hy)).1) k)
    (hu.mul_right ((|C| / blockMinGram D y₁) ^ k)) (q := q + n * k)
    fun γ => ⟨mul_nonneg (e γ).1 (by positivity), fun y hy => ?_⟩
  have a := (K.norm2 (F γ y) k γ hy).trans_le ((e γ).2 y hy)
  have s := sq_matrixPointMap_segment_eq H h₁ hy
  have p := mul_pos (norm_pos_iff.2 (matrixPointMap_tensor_ne_zero H h₁ hy)) (K.pos y hy).1
  obtain ⟨g2, hGBound, -, hGSpec, -⟩ := h y hy
  rw [automorphyFactor6, div_pow, div_div_eq_mul_div, ← div_mul_eq_mul_div, norm_mul, norm_pow, mul_assoc, ← mul_pow] at a
  have hYSpec := (h y₁ h₁).2.1
  generalize ‖D.idx5 (tensor2 D y₁) y‖ * segmentProfile h₁ y = ν at a s p
  generalize blockMinGram D y = G at s g2 hGBound hGSpec
  generalize blockMinGram D y₁ = G₁ at s g1 hYSpec ⊢
  have n1 : ν ^ 2 ≤ ν := pow_le_of_le_one p.le
    ((sq_le_one_iff₀ p.le).1 (s.trans_le (mul_le_one₀ hGBound g1.le hYSpec))) two_ne_zero
  have z : 0 ≤ |C| / G₁ * (1 + ‖y‖) ^ n := mul_nonneg (div_nonneg (abs_nonneg C) g1.le) (by positivity)
  have hOneLeNu : 1 ≤ ν * (|C| / G₁ * (1 + ‖y‖) ^ n) := calc
    _ ≤ |C| * (1 + ‖y‖) ^ n * G := hGSpec.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) g2.le)
    _ = ν ^ 2 * (|C| / G₁ * (1 + ‖y‖) ^ n) := by rw [s]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right n1 z
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) hOneLeNu)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right a (pow_nonneg z k)).trans_eq (by rw [mul_pow, pow_add, pow_mul]; ring)

theorem exists_poincare_approximants (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ f ∈ D.polynomialGrowthFunctions, ∃ E : ℕ → Vec2 D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.IsAutomorphicForm M k (E k) ∧ Control D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.level2 M => f (act2 γ.1 y) / D.idx5 (tensor2 D y₁ * domainActionMatrix D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.idx5 (tensor2 D y₁) y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.level2 M, act2 γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (blockMinGram D y * blockMinGram D y₁) ^ k) atTop (𝓝 0) := by
  obtain ⟨O, o, s⟩ := tensorEval H h₁ h3
  obtain ⟨c, -⟩ := H.height_bound_of_offdiag D
  have K := discriminant_estimates_le_bound (M := M) H h₁
  refine ⟨O, o, fun f hf => ?_⟩
  have b : ∃ (C : ℝ) (p : ℕ), ∀ γ : D.level2 M, ∀ y ∈ D.X, ‖f (act2 γ.1 y)‖ ≤ C * ((1 + ‖y‖) * (1 + ‖act2 γ.1 y‖)) ^ p :=
    let ⟨C, p, e⟩ := hf.2
    ⟨|C|, p, fun γ y hy => (e _ (K.mem γ y hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (one_le_one_add_norm3 y)) p) (by positivity) (abs_nonneg C))⟩
  obtain ⟨s1, s2⟩ := s (fun γ y => f (act2 γ.1 y)) (fun γ => (polyGrowth_comp_arithmeticAction c (H.isAut_unipotent_real γ) hf).1) b
  have sq : ∀ k, ∀ y ∈ D.X, (‖∑' γ, f (act2 γ.1 y) / automorphyFactor6 y₁ M γ y ^ k‖ * segmentProfile h₁ y ^ k) ^ 2 = ‖∑' γ : D.level2 M, f (act2 γ.1 y) /
      D.idx5 (tensor2 D y₁ * domainActionMatrix D γ.1) y ^ k‖ ^ 2 * (blockMinGram D y * blockMinGram D y₁) ^ k := fun k y hy => by
    rw [← tsum_div_pow_mul_eq, ← sq_matrixPointMap_segment_eq H h₁ hy, norm_mul, norm_pow]
    ring
  refine ⟨fun k y => ∑' γ : D.level2 M, f (act2 γ.1 y) / D.idx5 (tensor2 D y₁ * domainActionMatrix D γ.1) y ^ k, ?_,
    s2.congr_right fun y _ => congrArg f (arithmeticAction_one_apply y), fun y hy ne => ?_⟩
  · filter_upwards [s1, K.boundedStepPoints hf.2] with k ⟨m, scaleChain⟩ ⟨B, e⟩
    refine ⟨⟨m, fun δ hδ y hy => ?_⟩, ⟨B ^ 2 / blockMinGram D y₁ ^ k, fun y hy => ?_⟩, fun y hy => (scaleChain y hy).hasSum⟩
    · have l := K.extendedGroupLaw (h := f) k ⟨δ, hδ⟩ hy
      simp only [exists_bezout_on_zero_locus, unipotentCriterion_holds, ← tsum_div_pow_mul_eq] at l
      rw [automorphyFactor6, (finite_coord_valuations_below_one H.cn (H.isAut_unipotent_real ⟨δ, hδ⟩) hy).2.1, mul_left_comm, ← mul_pow, div_mul_cancel₀ _ (matrixPointMap_tensor_ne_zero H h₁ hy), mul_pow] at l
      exact mul_right_cancel₀ (pow_ne_zero k (matrixPointMap_tensor_ne_zero H h₁ (K.mem ⟨δ, hδ⟩ y hy))) (l.trans (by unfold domainActionMatrix; ring))
    · rw [le_div_iff₀ (pow_pos (blockMinGram_pos2 H.ch H.idealUnit h₁) k), mul_assoc, ← mul_pow]
      exact (sq k y hy).symm.trans_le (pow_le_pow_left₀ (by unfold segmentProfile; positivity) (e y hy) 2)
  · simpa only [sq _ y hy, zero_pow two_ne_zero] using
      (K.topPath b hy fun γ => segmentProfile_lt_one H h₁ (K.mem γ y hy) (ne _ γ.2)).pow 2
omit h₁

theorem compatibility_holds : HasPermutationExpansion := fun _ _ _ h3 _ h₁ => let ⟨O, o, h⟩ := exists_poincare_approximants H h₁ h3; ⟨_, O, o, fun _ => matrixPointMap_tensor_ne_zero H h₁, h⟩
theorem exists_local_poincare_approx : ∀ (D : Datum2) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : SquareMatrix D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
    ‖D.idx5 g y₁‖ = blockMinGram D y₁ ∧ ∀ f ∈ D.polynomialGrowthFunctions, ∃ E : ℕ → Vec2 D.n ℝ → ℂ, (∀ᶠ k in atTop, D.IsAutomorphicForm M k (E k) ∧ Control D k (E k)) ∧
      TendstoUniformlyOn (fun k y => E k y * D.idx5 g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.level2 M, act2 γ y ≠ y₁) →
        Tendsto (fun k => ‖E k y‖ ^ 2 * (blockMinGram D y * blockMinGram D y₁) ^ k) atTop (𝓝 0) := fun _ _ _ h3 _ h₁ =>
  let ⟨O, o, h⟩ := exists_poincare_approximants H h₁ h3
  ⟨_, O, o, rfl, fun f hf => (h f hf).imp fun _ e => ⟨e.1.mono fun _ a => ⟨a.1, a.2.1⟩, e.2⟩⟩

theorem equivariant_matrix_form_holds : existsEquivariantMatrixForm := fun D M _ h3 y₁ h₁ => by
  obtain ⟨O, o, s⟩ := tensorEval H h₁ h3
  obtain ⟨c, -⟩ := H.height_bound_of_offdiag D
  obtain ⟨C, C0, h⟩ := exists_entry_bound_of_automorph (D := D) H.hc
  obtain ⟨C₁, n, h', -⟩ := (H.cn D).2.2.2.2
  obtain ⟨B, hB⟩ := partitionEntropy ((tailComplementSum.of_bounded2 fun y : D.X => (h' y y.2).2.2.2.2).map (e2_mulVec_basepoint.matrix_map continuous_norm) fun _ => rfl)
  have s' := fun i j => s (fun γ y => (domainActionMatrix D γ.1⁻¹ * E D (act2 γ.1 y)) i j)
    (fun γ => (polyGrowth_comp_arithmeticAction c (H.isAut_unipotent_real γ) (((entrywiseIn.const (domainActionMatrix D γ.1⁻¹)).mul (hEMeasurable H.cn)) i j)).1) ⟨D.n * (C * B), 1, fun γ y hy => by
      have m := arithmeticAction_mem_of_terms (H.isAut_unipotent_real γ) hy
      have a := h _ (H.isAut_unipotent_real γ⁻¹) _ m i
      rw [← arithmeticAction_mul_apply, Subgroup.coe_inv, inv_mul_cancel, arithmeticAction_one_apply] at a
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (norm_mul _ _).trans_le (mul_le_mul
        ((norm_intCast _).trans_le (a k)) (le_of_abs_le (hB ⟨_, m⟩ k j)) (norm_nonneg _) (by positivity))).trans_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring⟩
  let G : ℕ → Vec2 D.n ℝ → SquareMatrix D.n ℂ := fun k y =>
    of fun i j => ∑' γ : D.level2 M, (domainActionMatrix D γ.1⁻¹ * E D (act2 γ.1 y)) i j / D.idx5 (tensor2 D y₁ * domainActionMatrix D γ.1) y ^ k
  have l : Tendsto (fun k => D.idx5 (tensor2 D y₁) y₁ ^ k • G k y₁) atTop (𝓝 (domainActionMatrix D 1⁻¹ * E D (act2 1 y₁))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      ((s' i j).2.tendsto_at (mem_of_mem_nhdsWithin h₁ o)).congr fun k => mul_comm _ _
  rw [inv_one, arithmeticAction_one_apply, show domainActionMatrix D 1 = 1 from cast_integral_matrix_one, one_mul] at l
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (s' i j).1,
    ((continuous_id.matrix_det.tendsto _).comp l).eventually_ne (chart_single_step_contraction H.ch H.idealUnit h₁).u.ne_zero] with k a d
  have hs : ∀ y ∈ D.X, HasSum (fun γ : D.level2 M => (D.idx5 (tensor2 D y₁ * domainActionMatrix D γ.1) y ^ k)⁻¹ • (domainActionMatrix D γ.1⁻¹ * E D (act2 γ.1 y)))
      (G k y) := fun y hy => Pi.hasSum.2 fun i => Pi.hasSum.2 fun j =>
    hasSum_congr2 ((a i j).2 y hy).hasSum fun γ => by simp only [div_eq_inv_mul]; rfl
  refine ⟨G k, fun i j => (a i j).1, fun z => d ((det_smul _ _).trans (mul_eq_zero_of_right _ z)), fun y hy =>
    ⟨(((hs y hy).mul_left _).mul_right _).unique (hasSum_congr2 hasSum_zero fun γ => ?_), fun δ hδ =>
      (hs _ (arithmeticAction_mem_of_terms (H.isAut_unipotent_real ⟨δ, hδ⟩) hy)).unique (hasSum_congr2 ((((Equiv.mulRight (⟨δ, hδ⟩ : D.level2 M)).hasSum_iff.2
        (hs y hy)).mul_left (domainActionMatrix D δ)).const_smul (D.idx5 (domainActionMatrix D δ) y ^ k)) fun γ => ?_)⟩⟩
  · have m := (modularAction hy (integral_automorph_props (H.isAut_unipotent_real γ)).1 ((integral_automorph_props (H.isAut_unipotent_real γ)).2.2 y hy)).b
    rw [show (domainActionMatrix D γ.1)⁻¹ = domainActionMatrix D γ.1⁻¹ from inv_eq_right_inv (cast_integral_matrix_inv_products γ.1).1] at m
    beta_reduce
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc, mul_assoc, ← (chart_single_step_contraction H.ch H.idealUnit (arithmeticAction_mem_of_terms (H.isAut_unipotent_real γ) hy)).a,
      ← mul_assoc (domainActionMatrix D _), sub_mul, one_mul, mul_mul_of_mul_eq m, sub_self, smul_zero]
  · have z := finite_coord_valuations_below_one (γ := δ) H.cn (H.isAut_unipotent_real ⟨δ, hδ⟩) hy
    simp only [Function.comp, Equiv.coe_mulRight, Subgroup.coe_mul, Matrix.mul_smul, smul_smul, arithmeticAction_mul_apply]
    rw [← mul_assoc (domainActionMatrix D δ), ← action_mul6, _root_.mul_inv_rev, mul_inv_cancel_left, action_mul6, ← mul_assoc (tensor2 D y₁), z.2.1, mul_pow,
      mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero k z.1), mul_one]

end PureShimura2.EntrywiseAnalyticAt.P
