/- Reading edition
In complete CAT(0) cones, builds runningMeanLimit for IsSwapSymmetric sequences via
barycenters and bounds runningMean error and AsymptoticCompatibility centered sums.
-/

module

public import P.PrimeCoordinates.E.EquivariantDimensionMapsAndFiltrations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

section Cone
variable {X Y : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y]
def IsSwapSymmetric (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧ ∀ n, f (x n) = x (Equiv.swap i j n)
def runningMeanLimit (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (runningMean x)
def partialBoxSum (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => partialBoxSum x n ⊞₂ x n
theorem partial_box_sum_eq_box_sum (x : ℕ → X) (n : ℕ) : partialBoxSum x n = boxSum x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [partialBoxSum, boxSum, ih]
theorem partial_box_sum_succ_eq_smul_mean (x : ℕ → X) (n : ℕ) : partialBoxSum x (n + 1) = ((n : ℝ≥0) + 1) • runningMean x n := by
  rw [inductiveMean_eq_inv_smul_sum, partial_box_sum_eq_box_sum, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem sum_inner_le_partial_box_sum_inner (x : ℕ → X) (n : ℕ) (ξ : X) : ∑ i ∈ Finset.range n, pairing2 (x i) ξ ≤ pairing2 (partialBoxSum x n) ξ := by
  simpa only [partial_box_sum_eq_box_sum, inner_comm ξ] using sum_inner_le_inner_sum ξ x n
variable {x : ℕ → X}

private structure IsEquidistantCenter (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [CompleteCATZeroSpace X] in
private theorem map_zero_of_commutes_smul {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) : f 0 = 0 := by
  simpa using hs 0 0

omit [CompleteCATZeroSpace X] in
theorem IsSwapSymmetric.norm_eq2 (h : IsSwapSymmetric x) (i : ℕ) : norm2 (x i) = norm2 (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  rw [norm2, norm2, ← hf.dist_eq (x 0), hx, map_zero_of_commutes_smul hs, Equiv.swap_apply_left]

omit [MetricCone X] [CompleteCATZeroSpace X] in
private theorem dist_eq_of_fixed_by_swap {f : X → X} (hf : Isometry f) {i j : ℕ} (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  rw [← hf.dist_eq y, hy, hx, Equiv.swap_apply_left]

private def prefixBarycenter (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; weightedBarycenter (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem sum_uniform_weights_eq_one (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_one_div_cancel (by positivity)]

private theorem IsSwapSymmetric.barycenter_dist_eq (h : IsSwapSymmetric x) {n i : ℕ} (hi : i ≤ n) :
    dist (prefixBarycenter x n) (x i) = dist (prefixBarycenter x n) (x 0) := by
  have : Nonempty X := ⟨0⟩
  obtain ⟨f, hf, -, hx⟩ := h i 0
  refine dist_eq_of_fixed_by_swap hf hx ?_
  have pos : ∀ k ∈ Finset.range (n + 1), 0 ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [prefixBarycenter, isometry_barycenter _ _ _ pos (sum_uniform_weights_eq_one n) hf]
  simp only [hx]
  refine barycenter_reindex _ _ _ pos (sum_uniform_weights_eq_one n) _ (Equiv.swap i 0) fun k => ?_
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp only [Finset.mem_range] <;> omega

private theorem IsSwapSymmetric.barycenter_variance_le2 (h : IsSwapSymmetric x) (n : ℕ) (y : X) : dist y (prefixBarycenter x n) ^ 2 + dist (prefixBarycenter x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  have : Nonempty X := ⟨0⟩
  have var : dist y (prefixBarycenter x n) ^ 2 + ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (prefixBarycenter x n) (x i) ^ 2 ≤ _ :=
    barycenter_variance_le _ _ x (fun _ _ => by positivity) (sum_uniform_weights_eq_one n) y
  rw [Finset.sum_congr rfl fun i hi => by rw [h.barycenter_dist_eq (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))],
    ← Finset.sum_mul, sum_uniform_weights_eq_one, one_mul, ← Finset.mul_sum] at var
  exact var

private theorem IsSwapSymmetric.barycenter_variance_le_of_equidist (h : IsSwapSymmetric x) (n : ℕ) {y : X} {r : ℝ} (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (prefixBarycenter x n) ^ 2 + dist (prefixBarycenter x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have var := h.barycenter_variance_le2 n y
  rwa [Finset.sum_congr rfl fun i hi => by rw [hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))], Finset.mul_sum,
    ← Finset.sum_mul, sum_uniform_weights_eq_one, one_mul] at var

private theorem IsSwapSymmetric.cauchy_seq_barycenter (h : IsSwapSymmetric x) : CauchySeq (prefixBarycenter x) := by
  have step : ∀ {n m}, n ≤ m →
      dist (prefixBarycenter x m) (prefixBarycenter x n) ^ 2 + dist (prefixBarycenter x n) (x 0) ^ 2 ≤ dist (prefixBarycenter x m) (x 0) ^ 2 :=
    fun hnm => h.barycenter_variance_le_of_equidist _ fun i hi => h.barycenter_dist_eq (hi.trans hnm)
  have mono : Monotone fun n => dist (prefixBarycenter x n) (x 0) ^ 2 := fun n m hnm => by
    linarith [step hnm, sq_nonneg (dist (prefixBarycenter x m) (prefixBarycenter x n))]
  have bdd : BddAbove (Set.range fun n => dist (prefixBarycenter x n) (x 0) ^ 2) := by
    refine ⟨norm2 (x 0) ^ 2, Set.forall_mem_range.2 fun n => ?_⟩
    have := h.barycenter_variance_le_of_equidist n (y := 0) fun i _ => (dist_comm _ _).trans (h.norm_eq2 i)
    linarith [sq_nonneg (dist 0 (prefixBarycenter x n))]
  have hCauchy := (tendsto_atTop_ciSup mono bdd).cauchySeq
  rw [Metric.cauchySeq_iff'] at hCauchy ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hCauchy (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  linarith [step hn, (abs_lt.1 (hN n hn)).2]

private theorem IsSwapSymmetric.exists_equidistant_center (h : IsSwapSymmetric x) : ∃ p, IsEquidistantCenter x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.cauchy_seq_barycenter
  refine ⟨p, fun i => ?_, fun y r hy => ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hp.dist tendsto_const_nhds) (hp.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop i] with n hn using h.barycenter_dist_eq hn
  · have hMaxTendsto : Tendsto (fun i => max (dist y (x i) ^ 2) (r ^ 2)) atTop (𝓝 (r ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy] with i hi using (max_eq_right (pow_le_pow_left₀ dist_nonneg hi 2)).symm
    refine le_of_tendsto_of_tendsto' (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
      (hMaxTendsto.cesaro.comp (tendsto_add_atTop_nat 1)) fun n => (h.barycenter_variance_le2 n y).trans ?_
    rw [Function.comp_apply, Nat.cast_succ, one_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le_max_left _ _) (by positivity)

omit [MetricCone X] [CompleteCATZeroSpace X] in
private theorem IsEquidistantCenter.eq_of_eventually_dist_le_radius {p y : X} (hp : IsEquidistantCenter x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

omit [MetricCone X] [CompleteCATZeroSpace X] in
private theorem IsEquidistantCenter.fixed_of_isometry {p : X} (hp : IsEquidistantCenter x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p := by
  refine hp.eq_of_eventually_dist_le_radius ?_
  filter_upwards [hx] with i hi
  rw [← hi, hf.dist_eq, hp.dist_eq]

private theorem eventually_swap_eq_self (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'

omit [CompleteCATZeroSpace X] in
private theorem IsEquidistantCenter.pythagorean_le_of_swap_fixed {p y : X} (hp : IsEquidistantCenter x p) (h : IsSwapSymmetric x) {i : ℕ}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ n, f (x n) = x (Equiv.swap j i n)) → f y = y) :
    dist y p ^ 2 + dist p (x i) ^ 2 ≤ dist y (x i) ^ 2 := by
  rw [hp.dist_eq i]
  refine hp.var y _ (hy.mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j i
  exact (dist_eq_of_fixed_by_swap hf hx (hj f hf hs hx)).le

private theorem IsEquidistantCenter.dist_running_mean_center_sq_le {p : X} (hp : IsEquidistantCenter x p) (h : IsSwapSymmetric x) (n : ℕ) :
    dist (runningMean x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine dist_iterMean_sq_le_div n (fun i _ => ((dist_comm _ _).trans (hp.dist_eq i)).le) fun i _ => hp.pythagorean_le_of_swap_fixed h ?_
  filter_upwards [eventually_gt_atTop i] with j hj f hf _ hx
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  rw [isometry_iterMean hf]
  refine dist_iterMean_le i fun k hk => ?_
  rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), dist_self]

private theorem IsEquidistantCenter.running_mean_tendsto_center {p : X} (hp : IsEquidistantCenter x p) (h : IsSwapSymmetric x) : Tendsto (runningMean x) atTop (𝓝 p) := by
  have hSqrtTendsto : Tendsto (fun n : ℕ => √(dist p (x 0) ^ 2 / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2)).sqrt
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le (hp.dist_running_mean_center_sq_le h n)) hSqrtTendsto)

private theorem IsSwapSymmetric.limit_is_equidistant_center (h : IsSwapSymmetric x) : IsEquidistantCenter x (runningMeanLimit x) := by
  obtain ⟨p, hp⟩ := h.exists_equidistant_center
  rwa [runningMeanLimit, (hp.running_mean_tendsto_center h).limUnder_eq]

theorem IsSwapSymmetric.dist_inductive_mean_sq_le (h : IsSwapSymmetric x) (n : ℕ) :
    dist (runningMean x n) (runningMeanLimit x) ^ 2 ≤ dist (x 0) (runningMeanLimit x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]
  exact h.limit_is_equidistant_center.dist_running_mean_center_sq_le h n
theorem IsSwapSymmetric.tendsto_average (h : IsSwapSymmetric x) : Tendsto (runningMean x) atTop (𝓝 (runningMeanLimit x)) := h.limit_is_equidistant_center.running_mean_tendsto_center h
theorem IsSwapSymmetric.limit_fixed_of_eventually_fixed (h : IsSwapSymmetric x) {f : X → X} (hf : Isometry f) (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (runningMeanLimit x) = runningMeanLimit x := h.limit_is_equidistant_center.fixed_of_isometry hf hx
theorem IsSwapSymmetric.limit_fixed_by_swap (h : IsSwapSymmetric x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (runningMeanLimit x) = runningMeanLimit x :=
  h.limit_fixed_of_eventually_fixed hf ((eventually_swap_eq_self i j).mono fun n hn => by rw [hx, hn])
theorem IsSwapSymmetric.inner_limit_eq_norm_sq (h : IsSwapSymmetric x) (i : ℕ) : pairing2 (x i) (runningMeanLimit x) = norm2 (runningMeanLimit x) ^ 2 := by
  have upperRay : ∀ t : ℝ≥0, dist (t • runningMeanLimit x) (runningMeanLimit x) ^ 2 + dist (runningMeanLimit x) (x i) ^ 2 ≤ dist (t • runningMeanLimit x) (x i) ^ 2 := fun t =>
    h.limit_is_equidistant_center.pythagorean_le_of_swap_fixed h (.of_forall fun j f hf hs hx => by rw [hs, h.limit_fixed_by_swap hf hx])
  have h₀ := upperRay 0
  have h₂ := upperRay 2
  simp only [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_left2, inner_self, inner_comm (runningMeanLimit x), NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  linarith
theorem IsSwapSymmetric.dist_limit_sq_eq_norm_sq_sub (h : IsSwapSymmetric x) (i : ℕ) : dist (x i) (runningMeanLimit x) ^ 2 = norm2 (x 0) ^ 2 - norm2 (runningMeanLimit x) ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_inner, h.inner_limit_eq_norm_sq, h.norm_eq2]; ring
theorem IsSwapSymmetric.norm_limit_le2 (h : IsSwapSymmetric x) : norm2 (runningMeanLimit x) ≤ norm2 (x 0) :=
  le_of_sq_le_sq (by linarith [h.dist_limit_sq_eq_norm_sq_sub 0, sq_nonneg (dist (x 0) (runningMeanLimit x))]) (normOf_nonneg _)
theorem IsSwapSymmetric.limit_mem_of_eventually_mem (h : IsSwapSymmetric x) {C : Set X} (hC : NonemptyClosedConvexSet C) (hx : ∀ᶠ i in atTop, x i ∈ C) : runningMeanLimit x ∈ C := by
  have : proj C (runningMeanLimit x) = runningMeanLimit x := by
    refine h.limit_is_equidistant_center.eq_of_eventually_dist_le_radius (hx.mono fun i hi => ?_)
    have := (lipschitz_proj hC).dist_le_mul (runningMeanLimit x) (x i)
    rwa [proj_eq_self hC hi, NNReal.coe_one, one_mul, h.limit_is_equidistant_center.dist_eq] at this
  exact this ▸ proj_mem hC _
theorem inner_superlevel_closed_convex {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ pairing2 z ξ) : NonemptyClosedConvexSet {z | t ≤ pairing2 z ξ} := by
  refine ⟨isClosed_le continuous_const (continuous_inner2.comp (Continuous.prodMk_left ξ)), fun y hy z hz s hs => ?_, ne⟩
  have := geodesic_concave_inner ξ y z s hs
  simp only [Set.mem_ofPred_eq, inner_comm _ ξ] at hy hz ⊢
  nlinarith [hs.1, hs.2]
theorem IsSwapSymmetric.le_inner_limit_of_eventually (h : IsSwapSymmetric x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ pairing2 (x i) ξ) : t ≤ pairing2 (runningMeanLimit x) ξ :=
  h.limit_mem_of_eventually_mem (inner_superlevel_closed_convex (ht.exists.elim fun i hi => ⟨x i, hi⟩)) ht
theorem IsSwapSymmetric.subsequence_symmetric_same_limit (h : IsSwapSymmetric x) (ι : ℕ ↪ ℕ) : IsSwapSymmetric (x ∘ ι) ∧ runningMeanLimit (x ∘ ι) = runningMeanLimit x := by
  have h' : IsSwapSymmetric (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [Function.comp_apply, hx, ι.injective.swap_apply, Function.comp_apply]⟩
  have const : ∀ i, dist (runningMeanLimit (x ∘ ι)) (x i) = dist (runningMeanLimit (x ∘ ι)) (x (ι 0)) := fun i => by
    obtain ⟨f, hf, -, hx⟩ := h i (ι 0)
    refine dist_eq_of_fixed_by_swap hf hx (h'.limit_fixed_of_eventually_fixed hf ?_)
    filter_upwards [ι.injective.nat_tendsto_atTop.eventually (eventually_swap_eq_self i (ι 0))] with n hn
    rw [Function.comp_apply, hx, hn]
  refine ⟨h', h.limit_is_equidistant_center.eq_of_eventually_dist_le_radius (.of_forall fun i => ?_)⟩
  have := h'.limit_is_equidistant_center.var (runningMeanLimit x) _ (.of_forall fun k => (h.limit_is_equidistant_center.dist_eq (ι k)).le)
  rw [const]
  exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
theorem IsSwapSymmetric.isometry_map_limit (h : IsSwapSymmetric x) {f : X → Y} (hf : Isometry f) : f (runningMeanLimit x) = runningMeanLimit (f ∘ x) := by
  have lim : Tendsto (runningMean (f ∘ x)) atTop (𝓝 (f (runningMeanLimit x))) :=
    ((hf.continuous.tendsto _).comp h.tendsto_average).congr fun n => isometry_iterMean hf x n
  exact lim.limUnder_eq.symm
theorem inner_lower_bound_nonpos_of_growth {ξ : X} {C t : ℝ} (h : ∀ n, norm2 (partialBoxSum x n) ^ 2 ≤ C * n) (ht : ∀ i, t ≤ pairing2 (x i) ξ) :
    t ≤ 0 := by
  refine le_of_not_gt fun pos => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C * norm2 ξ ^ 2 / t ^ 2) 0)
  have n0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have hNormLt : C * norm2 ξ ^ 2 < n * t ^ 2 := (div_lt_iff₀ (by positivity)).1 ((le_max_left _ _).trans_lt hn)
  have low : n * t ≤ norm2 (partialBoxSum x n) * norm2 ξ := by
    have := Finset.card_nsmul_le_sum (Finset.range n) _ t fun i _ => ht i
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact this.trans ((sum_inner_le_partial_box_sum_inner x n ξ).trans ((le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _)))
  have sq := pow_le_pow_left₀ (by positivity) low 2
  have := mul_le_mul_of_nonneg_right (h n) (sq_nonneg (norm2 ξ))
  nlinarith [mul_lt_mul_of_pos_left hNormLt n0]

private theorem IsSwapSymmetric.translate_by_smul_limit (h : IsSwapSymmetric x) (r : ℝ≥0) :
    IsSwapSymmetric (fun i => r • runningMeanLimit x ⊞₂ x i) ∧ runningMeanLimit (fun i => r • runningMeanLimit x ⊞₂ x i) = (r + 1) • runningMeanLimit x := by
  have h' : IsSwapSymmetric fun i => r • runningMeanLimit x ⊞₂ x i := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [map_box_of_dist_eq hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.limit_fixed_by_swap hf hx, hx]⟩
  refine ⟨h', ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = runningMeanLimit fun i => r • runningMeanLimit x ⊞₂ x i := ⟨_, rfl⟩
  have split : ∀ y : X, (r + 1) • y = r • y ⊞₂ y := fun y => by rw [← smul_box_smul_same, one_smul]
  have hDistLe : ∀ i, dist q (r • runningMeanLimit x ⊞₂ x i) ≤ dist (runningMeanLimit x) (x 0) := fun i => by
    have := h'.limit_is_equidistant_center.var ((r + 1) • runningMeanLimit x) (dist (runningMeanLimit x) (x 0)) (.of_forall fun k => by
      simpa only [split, dist_self, zero_add, h.limit_is_equidistant_center.dist_eq k] using dist_box_le_add_dist (r • runningMeanLimit x) (runningMeanLimit x) (r • runningMeanLimit x) (x k))
    rw [← h'.limit_is_equidistant_center.dist_eq i, ← hq] at this
    exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
  have ne : r + 1 ≠ 0 := by positivity
  have back : (r + 1)⁻¹ • q = runningMeanLimit x := by
    refine h.limit_is_equidistant_center.eq_of_eventually_dist_le_radius (.of_forall fun i => ?_)
    refine le_of_mul_le_mul_left (a := ((r + 1 : ℝ≥0) : ℝ)) ?_ (by positivity)
    have h₁ := dist_box_le_add_dist (r • runningMeanLimit x) (x i) (r • x i) (x i)
    rw [dist_self, MetricCone.dist_smul_smul, h.limit_is_equidistant_center.dist_eq i, ← split] at h₁
    have h₂ := dist_triangle q (r • runningMeanLimit x ⊞₂ x i) ((r + 1) • x i)
    rw [← MetricCone.dist_smul_smul, smul_inv_smul₀ ne]
    push_cast
    linarith [hDistLe i]
  rw [← hq, ← back, smul_inv_smul₀ ne]

private theorem inner_smul_box_self (b y : X) (r : ℝ≥0) : pairing2 b (r • b ⊞₂ y) = r * norm2 b ^ 2 + pairing2 b y := by
  obtain rfl | ne := eq_or_ne r 0
  · simp
  have e : pairing2 (r • b) (r • b ⊞₂ y) = norm2 (r • b) ^ 2 + pairing2 (r • b) y := by
    rw [pairing2, normOf_box_sq, dist_self_box]; ring
  rw [inner_smul_left2, inner_smul_left2, normOf_smul] at e
  exact mul_left_cancel₀ (NNReal.coe_ne_zero.2 ne) (by linarith)

private theorem IsSwapSymmetric.translated_dist_sq_lower_bound (h : IsSwapSymmetric x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    norm2 (x n) ^ 2 + norm2 y ^ 2 - 2 * pairing2 y (runningMeanLimit x) ≤ dist (r • runningMeanLimit x ⊞₂ x n) (r • runningMeanLimit x ⊞₂ y) ^ 2 := by
  obtain ⟨h', e⟩ := h.translate_by_smul_limit r
  have le : pairing2 (r • runningMeanLimit x ⊞₂ x n) (r • runningMeanLimit x ⊞₂ y) ≤ pairing2 ((r + 1) • runningMeanLimit x) (r • runningMeanLimit x ⊞₂ y) := by
    refine e ▸ h'.le_inner_limit_of_eventually (hy.mono fun j hj => ?_)
    obtain ⟨f, hf, hs, hx⟩ := h j n
    have box : ∀ z, f (r • runningMeanLimit x ⊞₂ z) = r • runningMeanLimit x ⊞₂ f z := fun z => by
      rw [map_box_of_dist_eq hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.limit_fixed_by_swap hf hx]
    rw [← inner_isometry_of_map_zero hf (map_zero_of_commutes_smul hs) (r • runningMeanLimit x ⊞₂ x j), box, box, hj f hf hs hx, hx, Equiv.swap_apply_left]
  rw [inner_smul_left2, inner_smul_box_self] at le
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, normOf_box_sq, inner_smul_left2, inner_smul_left2, normOf_smul, inner_comm _ (x n), h.inner_limit_eq_norm_sq, inner_comm y]
  push_cast at le
  linarith

omit [MetricCone X] [MetricCone Y] in
private theorem dist_map_mid_sq_le {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have hHalfMem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := hc.dist_le_mul (mid u v) u
  have h₂ := hc.dist_le_mul (mid u v) v
  rw [NNReal.coe_one, one_mul, dist_comm (mid u v), mid, dist_left_geodesic u v hHalfMem] at h₁
  rw [NNReal.coe_one, one_mul, mid, dist_geodesic_right u v hHalfMem] at h₂
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
  have := dist_mid_sq_le (c u) (c v) (c (interp u v (1 / 2)))
  rw [mid] at ⊢
  linarith

section PairingSumZero
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : PairingSumZero n n' y) (hz : PairingSumZero n n' z)
include o hy
private theorem orthogonal_box_smul (a : ℝ≥0) : PairingSumZero n n' (y ⊞₂ a • n) := hy.box o ((compatible_self_of_box_eq_zero o).smul a)
private theorem box_cancel_opposite_smul (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  have o' : n' ⊞₂ n = 0 := (box_comm _ _).trans o
  rw [← (PairingSumZero.box_smul_add_and_cancel o' (orthogonal_box_smul o hy a).symm a t).1, PairingSumZero.box_add_cancel_of_orthogonal (smul_box_eq_zero o a) (hy.smul_left2 a)]
include hz
private theorem box_combine_parallel_translates (a t : ℝ≥0) : (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← PairingSumZero.box_assoc2 (smul_box_eq_zero o t) ((orthogonal_box_smul o hy a).smul_left2 t) (hz.smul_left2 t), box_comm _ z,
    ← PairingSumZero.box_assoc2 (smul_box_eq_zero o a) (hz.smul_left2 a) (hy.smul_left2 a), box_comm z, (PairingSumZero.box_smul_add_and_cancel o (hy.box o hz) a t).1]
end PairingSumZero

private structure AsymptoticConeMap (c : X → Y) (b : X) (b' : Y) : Prop where
  distBound2 : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  norm_eq2 : ∀ y, norm2 (c y) = norm2 y
  isOpposite : c b ⊞₂ b' = 0
  par : ∀ y, PairingSumZero (c b) b' (c y)
  pairing_preserved : ∀ y, pairing2 (c y) (c b) = pairing2 y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop (𝓝 (dist (c y) (c z)))

namespace AsymptoticConeMap
variable {c : X → Y} {b : X} {b' : Y}
private theorem opposite_box_map_eq_zero (hc : AsymptoticConeMap c b b') : b' ⊞₂ c b = 0 := (box_comm _ _).trans hc.isOpposite
private theorem map_box_smul_base (hc : AsymptoticConeMap c b b') (y : X) (r : ℝ≥0) : c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [map_box_of_dist_eq hc.distBound2 hc.smul, hc.smul]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, hc.norm_eq2, hc.norm_eq2, hc.smul, inner_smul_right2,
    inner_smul_right2, hc.pairing_preserved]
private theorem tendsto_translated_box_error_zero (hc : AsymptoticConeMap c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim : Tendsto (fun r : ℝ≥0 => √(dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2)) atTop (𝓝 0) := by
    have := (((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)).sqrt
    rwa [_root_.sub_self, Real.sqrt_zero] at this
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => Real.le_sqrt_of_sq_le ?_) lim
  have := dist_map_mid_sq_le hc.distBound2 (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.map_box_smul_base, hc.map_box_smul_base, PairingSumZero.dist_box_right_eq_of_orthogonal (smul_box_eq_zero hc.isOpposite r) ((hc.par y).smul_left2 r) ((hc.par z).smul_left2 r)]
    at this
  rw [← box_combine_parallel_translates hc.isOpposite (hc.par y) (hc.par z), box_comm _ y, box_comm _ z]
  change dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, MetricCone.dist_smul_smul, mul_pow, NNReal.coe_ofNat]
  linarith
private theorem translated_image_closure_box_mem (hc : AsymptoticConeMap c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (hWitness : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← closure_closure]
  refine map_mem_closure₂ (f := MetricCone.box) continuous_box hu hWitness ?_
  rintro _ ⟨y, hy, s, rfl⟩ _ ⟨z, hz, t, rfl⟩
  have lim : Tendsto (fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (s + t)) • b') atTop
      (𝓝 ((c y ⊞₂ s • b') ⊞₂ (c z ⊞₂ t • b'))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) (hc.tendsto_translated_box_error_zero y z))
    rw [box_combine_parallel_translates hc.opposite_box_map_eq_zero (hc.par y).symm (hc.par z).symm,
      ← box_cancel_opposite_smul hc.isOpposite ((hc.par y).box hc.isOpposite (hc.par z)) (r + r)]
    exact (dist_box_le_add_dist _ _ _ _).trans_eq (by rw [dist_self, add_zero])
  exact mem_closure_of_tendsto lim
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
end AsymptoticConeMap

private theorem IsSwapSymmetric.centered_sum_inner_next_nonpos (h : IsSwapSymmetric x) {c : X → Y} {b' : Y} (hc : AsymptoticConeMap c (runningMeanLimit x) b') (n : ℕ) :
    pairing2 (partialBoxSum (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  let 𝒦 : Set X := {y | ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) → f (runningMeanLimit x) = runningMeanLimit x →
    (∀ i < n, f (x i) = x i) → f y = y}
  have upperRay : ∀ r : ℝ≥0, r • runningMeanLimit x ∈ 𝒦 := fun r f _ hs hb _ => by rw [hs, hb]
  have box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz f hf hs hb hx => by
    rw [map_box_of_dist_eq hf.lipschitzWith hs (hf.dist_eq _ _), hy f hf hs hb hx, hz f hf hs hb hx]
  have mem : ∀ m ≤ n, partialBoxSum (fun i => c (x i) ⊞₂ b') m ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
    intro m hm
    induction m with
    | zero => exact subset_closure ⟨_, upperRay 0, 0, by rw [hc.smul]; simp [partialBoxSum]⟩
    | succ m ih =>
      exact hc.translated_image_closure_box_mem upperRay box (ih (by omega))
        (subset_closure ⟨x m, fun f _ _ _ hx => hx m hm, 1, by rw [one_smul]⟩)
  refine closure_minimal (t := {w | pairing2 w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (continuous_inner2.comp (Continuous.prodMk_left _)) continuous_const) (mem n le_rfl)
  rintro _ ⟨y, hy, t, rfl⟩
  have var : norm2 (x n) ^ 2 + norm2 y ^ 2 - 2 * pairing2 y (runningMeanLimit x) ≤ dist (c (x n)) (c y) ^ 2 := by
    refine ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.translated_dist_sq_lower_bound ?_)
    filter_upwards [eventually_ge_atTop n] with j hj f hf hs hx
    refine hy f hf hs (h.limit_fixed_by_swap hf hx) fun i hi => ?_
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have next : PairingSumZero b' (c (runningMeanLimit x)) (c (x n) ⊞₂ b') := (hc.par _).symm.box hc.opposite_box_map_eq_zero (compatible_self_of_box_eq_zero hc.opposite_box_map_eq_zero)
  have level : pairing2 (c (x n) ⊞₂ b') b' = 0 := by
    have h₁ := hc.par (x n)
    rw [PairingSumZero, hc.pairing_preserved, h.inner_limit_eq_norm_sq] at h₁
    rw [inner_comm, PairingSumZero.inner_box_of_compatible hc.opposite_box_map_eq_zero (hc.par _).symm (compatible_self_of_box_eq_zero hc.opposite_box_map_eq_zero), inner_self, (norm_inner_dist_of_box_eq_zero hc.isOpposite).1, hc.norm_eq2,
      inner_comm]
    linarith
  have h₂ := hc.par y
  rw [PairingSumZero, hc.pairing_preserved] at h₂
  rw [dist_sq_eq_norm_sq_sub_inner, hc.norm_eq2, hc.norm_eq2, inner_comm (c _)] at var
  rw [Set.mem_ofPred_eq, inner_comm, PairingSumZero.inner_box_right_of_pairingSumZero (smul_box_eq_zero hc.opposite_box_map_eq_zero t) ((hc.par y).symm.smul_left2 t) (next.smul_left2 t),
    inner_smul_right2, level, inner_comm, PairingSumZero.inner_box_right_of_pairingSumZero hc.opposite_box_map_eq_zero (hc.par _).symm (hc.par y).symm]
  linarith

private theorem IsSwapSymmetric.centered_sum_norm_sq_le (h : IsSwapSymmetric x) {c : X → Y} {b' : Y} (hc : AsymptoticConeMap c (runningMeanLimit x) b') (n : ℕ) :
    norm2 (partialBoxSum (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (runningMeanLimit x) ^ 2 := by
  induction n with
  | zero => simp [partialBoxSum]
  | succ n ih =>
    have one : norm2 (c (x n) ⊞₂ b') ^ 2 = dist (x 0) (runningMeanLimit x) ^ 2 := by
      have h₁ := hc.par (x n)
      rw [PairingSumZero, hc.pairing_preserved, h.inner_limit_eq_norm_sq] at h₁
      rw [normOf_box_sq, (norm_inner_dist_of_box_eq_zero hc.isOpposite).1, hc.norm_eq2, hc.norm_eq2, h.norm_eq2, h.dist_limit_sq_eq_norm_sq_sub]
      linarith
    rw [partialBoxSum, normOf_box_sq, one]
    push_cast
    linarith [h.centered_sum_inner_next_nonpos hc n]
end Cone
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}
theorem compatible_set_closed {n n' : M.F} (h : Filtration2.IsOpposite n n') : NonemptyClosedConvexSet {z | Filtration2.CancelsOnSteps n n' z} := by
  simpa only [h.compatible_iff_inner_add_eq_zero, PairingSumZero] using isClosedCone_compatible h
theorem inner_nonneg_closed_convex (u : M.F) : NonemptyClosedConvexSet {z | 0 ≤ pairing2 z u} := inner_superlevel_closed_convex ⟨0, (inner_zero_left2 u).ge⟩
theorem IsSwapSymmetric.centered_filtration_sum_norm_sq_le {H : ℕ → M.F} (h : IsSwapSymmetric H) {c : FiniteRankModel.DimensionPreservingMap M N} {b' : N.F} (hc : FiniteRankModel.AsymptoticCompatibility c (runningMeanLimit H) b')
    (n : ℕ) : norm2 (partialBoxSum (fun i => c.toFiltration3 (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (runningMeanLimit H) ^ 2 :=
  h.centered_sum_norm_sq_le ⟨lipschitz_toFiltration c, toFiltration_smul c, norm_toFiltration c, hc.isOpposite, fun y => (hc.isOpposite.compatible_iff_inner_add_eq_zero _).1 (hc.eval_pairing_cancels y),
    hc.pairing_preserved, hc.dist_eq⟩ n

end AuxiliaryTheory.PrimeCoordinates
