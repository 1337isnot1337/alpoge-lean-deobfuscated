/- Reading edition
For sequences symmetric under swapping any two indices, constructs the limit of running
means as an equidistant center, bounds its norm, and records fixed-point and convexity
consequences.
-/

module

public import P.PrimeCoordinates.E.EquivariantFiltrationMorphisms

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

section Cone
variable {X Y : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [MetricSpace Y] [MetricCone Y]
  [CompleteCATZeroSpace Y]
def IsSwapSymmetric (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧
    ∀ n, f (x n) = x (Equiv.swap i j n)
def vertexProduct (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (runningMean x)
def partialBoxSum (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => partialBoxSum x n ⊞₂ x n
theorem partial_box_sum_eq_box_sum (x : ℕ → X) (n : ℕ) : partialBoxSum x n = boxSum x n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· ⊞₂ x n) ih
theorem partial_box_sum_succ_eq_smul_mean (x : ℕ → X) (n : ℕ) :
    partialBoxSum x (n + 1) = ((n : ℝ≥0) + 1) • runningMean x n := by
  rw [partial_box_sum_eq_box_sum, inductiveMean_eq_inv_smul_sum, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem sum_inner_le_partial_box_sum_inner (x : ℕ → X) (n : ℕ) (ξ : X) :
    ∑ i ∈ Finset.range n, pairing2 (x i) ξ ≤ pairing2 (partialBoxSum x n) ξ := by
  simpa only [inner_comm ξ, partial_box_sum_eq_box_sum] using sum_inner_le_inner_sum ξ x n
variable {x : ℕ → X}

private structure IsEquidistantCenter (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [CompleteCATZeroSpace X] in
private theorem map_zero_of_commutes_smul {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) :
    f 0 = 0 := by
  simpa using hs 0 0
omit [CompleteCATZeroSpace X] in
theorem IsSwapSymmetric.norm_eq2 (h : IsSwapSymmetric x) (i : ℕ) : norm2 (x i) = norm2 (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  simpa [norm2, hx, map_zero_of_commutes_smul hs] using hf.dist_eq (x 0) 0
omit [MetricCone X] [CompleteCATZeroSpace X] in
private theorem dist_eq_of_fixed_by_swap {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  simpa [hy, hx] using (hf.dist_eq y (x i)).symm
private def prefixBarycenter (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; weightedBarycenter (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem sum_uniform_weights_eq_one (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
private theorem IsSwapSymmetric.barycenter_dist_eq (h : IsSwapSymmetric x) {n i : ℕ} (hi : i ≤ n) :
    dist (prefixBarycenter x n) (x i) = dist (prefixBarycenter x n) (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h i 0
  refine dist_eq_of_fixed_by_swap hf hx ?_
  haveI : Nonempty X := ⟨0⟩
  have w : ∀ k ∈ Finset.range (n + 1), (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [prefixBarycenter, isometry_barycenter _ _ _ w (sum_uniform_weights_eq_one n) hf]
  simp only [hx]
  exact barycenter_reindex _ _ x w (sum_uniform_weights_eq_one n) _ (Equiv.swap i 0) fun k => by
    simp only [Finset.mem_range, Equiv.swap_apply_def]; split_ifs <;> omega
private theorem IsSwapSymmetric.barycenter_variance_le2 (h : IsSwapSymmetric x) (n : ℕ) (y : X) :
    dist y (prefixBarycenter x n) ^ 2 + dist (prefixBarycenter x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  haveI : Nonempty X := ⟨0⟩
  have hs : dist y (prefixBarycenter x n) ^ 2 +
      ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (prefixBarycenter x n) (x i) ^ 2 ≤ _ :=
    barycenter_variance_le _ _ x (fun _ _ => by positivity) (sum_uniform_weights_eq_one n) y
  rw [Finset.sum_congr rfl fun i hi => congrArg (fun d => 1 / ((n : ℝ) + 1) * d ^ 2)
    (h.barycenter_dist_eq (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), ← Finset.sum_mul, sum_uniform_weights_eq_one,
    one_mul] at hs
  rwa [Finset.mul_sum]
private theorem IsSwapSymmetric.barycenter_variance_le_of_equidist (h : IsSwapSymmetric x) (n : ℕ) {y : X} {r : ℝ}
    (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (prefixBarycenter x n) ^ 2 + dist (prefixBarycenter x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have := h.barycenter_variance_le2 n y
  rw [Finset.sum_congr rfl fun i hi =>
    congrArg (· ^ 2) (hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at this
  convert this using 1; push_cast; field_simp
private theorem IsSwapSymmetric.cauchy_seq_barycenter (h : IsSwapSymmetric x) : CauchySeq (prefixBarycenter x) := by
  have key : ∀ n m, n ≤ m →
      dist (prefixBarycenter x m) (prefixBarycenter x n) ^ 2 + dist (prefixBarycenter x n) (x 0) ^ 2 ≤ dist (prefixBarycenter x m) (x 0) ^ 2 :=
    fun n m hnm => h.barycenter_variance_le_of_equidist n fun i hi => h.barycenter_dist_eq (hi.trans hnm)
  have hbdd : BddAbove (Set.range fun n => dist (prefixBarycenter x n) (x 0) ^ 2) :=
    ⟨norm2 (x 0) ^ 2, by
      rintro _ ⟨n, rfl⟩
      have := h.barycenter_variance_le_of_equidist n (y := 0) fun i _ => (dist_comm _ _).trans (h.norm_eq2 i)
      nlinarith [sq_nonneg (dist 0 (prefixBarycenter x n))]⟩
  have ht := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => by
    nlinarith [key n (n + 1) n.le_succ]) hbdd
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have := key N n hn
  have := le_ciSup hbdd n
  have h2 := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at h2
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
private theorem IsSwapSymmetric.exists_equidistant_center (h : IsSwapSymmetric x) : ∃ p, IsEquidistantCenter x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.cauchy_seq_barycenter
  refine ⟨p, fun i => tendsto_nhds_unique (hp.dist tendsto_const_nhds)
    ((hp.dist tendsto_const_nhds).congr' ?_), fun y r hy => ?_⟩
  · filter_upwards [eventually_ge_atTop i] with n hn using (h.barycenter_dist_eq hn).symm
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  have hu : Tendsto (fun i => if i < N then dist y (x i) ^ 2 else r ^ 2) atTop (𝓝 (r ^ 2)) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun i hi => by simp [not_lt.2 hi]⟩)
  refine le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
    (hu.cesaro.comp (tendsto_add_atTop_nat 1)) (.of_forall fun n => (h.barycenter_variance_le2 n y).trans ?_)
  simp only [Function.comp_apply, Nat.cast_succ, one_div]
  gcongr with i
  split_ifs with hi
  · rfl
  · exact pow_le_pow_left₀ dist_nonneg (hN i (not_lt.1 hi)) 2
omit [MetricCone X] [CompleteCATZeroSpace X] in
private theorem IsEquidistantCenter.eq_of_eventually_dist_le_radius {p y : X} (hp : IsEquidistantCenter x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ y p])
omit [MetricCone X] [CompleteCATZeroSpace X] in
private theorem IsEquidistantCenter.fixed_of_isometry {p : X} (hp : IsEquidistantCenter x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p :=
  hp.eq_of_eventually_dist_le_radius (hx.mono fun i hi => by rw [← hi, hf.dist_eq, hp.dist_eq])
private theorem IsEquidistantCenter.dist_inductive_mean_sq_le {p : X} (hp : IsEquidistantCenter x p) (h : IsSwapSymmetric x) (n : ℕ) :
    dist (runningMean x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine dist_iterMean_sq_le_div n (fun i _ => by rw [dist_comm, hp.dist_eq]) fun i _ => ?_
  rw [hp.dist_eq]
  refine hp.var _ _ ((eventually_gt_atTop (i + 1)).mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j (i + 1)
  refine (dist_eq_of_fixed_by_swap hf hx ?_).le
  rw [isometry_iterMean hf]
  exact dist_le_zero.1 (dist_iterMean_le (r := 0) i fun k hk => by
    simp [hx, Equiv.swap_apply_of_ne_of_ne (show k ≠ j by omega) (show k ≠ i + 1 by omega)])
private theorem IsEquidistantCenter.tendsto_average {p : X} (hp : IsEquidistantCenter x p) (h : IsSwapSymmetric x) :
    Tendsto (runningMean x) atTop (𝓝 p) := by
  have := (squeeze_zero (fun n => sq_nonneg _) (fun n => (hp.dist_inductive_mean_sq_le h n).trans_eq
    (div_eq_mul_one_div _ _)) (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2))).sqrt
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa [Real.sqrt_sq dist_nonneg] using this)
private theorem IsSwapSymmetric.limit_is_equidistant_center (h : IsSwapSymmetric x) : IsEquidistantCenter x (vertexProduct x) := by
  obtain ⟨p, hp⟩ := h.exists_equidistant_center
  rwa [show vertexProduct x = p from (hp.tendsto_average h).limUnder_eq]
theorem IsSwapSymmetric.dist_inductive_mean_sq_le (h : IsSwapSymmetric x) (n : ℕ) :
    dist (runningMean x n) (vertexProduct x) ^ 2 ≤ dist (x 0) (vertexProduct x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]; exact h.limit_is_equidistant_center.dist_inductive_mean_sq_le h n
theorem IsSwapSymmetric.tendsto_average (h : IsSwapSymmetric x) : Tendsto (runningMean x) atTop (𝓝 (vertexProduct x)) :=
  h.limit_is_equidistant_center.tendsto_average h
theorem IsSwapSymmetric.limit_fixed_of_eventually_fixed (h : IsSwapSymmetric x) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (vertexProduct x) = vertexProduct x :=
  h.limit_is_equidistant_center.fixed_of_isometry hf hx
theorem IsSwapSymmetric.limit_fixed_by_swap (h : IsSwapSymmetric x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (vertexProduct x) = vertexProduct x :=
  h.limit_fixed_of_eventually_fixed hf ((eventually_gt_atTop (i + j)).mono fun n hn => by
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
theorem IsSwapSymmetric.inner_limit_eq_norm_sq (h : IsSwapSymmetric x) (i : ℕ) : pairing2 (x i) (vertexProduct x) = norm2 (vertexProduct x) ^ 2 := by
  have key : ∀ a : ℝ≥0, dist (a • vertexProduct x) (vertexProduct x) ^ 2 + dist (vertexProduct x) (x 0) ^ 2 ≤
      dist (a • vertexProduct x) (x 0) ^ 2 := fun a =>
    h.limit_is_equidistant_center.var _ _ (.of_forall fun k => by
      obtain ⟨f, hf, hs, hx⟩ := h 0 k
      exact (dist_eq_of_fixed_by_swap hf hx (by rw [hs, h.limit_fixed_by_swap hf hx])).ge)
  have e : pairing2 (x i) (vertexProduct x) = pairing2 (x 0) (vertexProduct x) := by
    simp only [pairing2, h.norm_eq2 i, dist_comm (x i), h.limit_is_equidistant_center.dist_eq i, dist_comm (x 0)]
  have hKeyZero := key 0
  have hKeyTwo := key 2
  simp only [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_left2, inner_self, MetricCone.zero_smul2, normOf_zero,
    gram_zero_left4] at hKeyZero hKeyTwo
  rw [e, inner_comm]
  push_cast at hKeyZero hKeyTwo
  ring_nf at hKeyZero hKeyTwo ⊢
  linarith
theorem IsSwapSymmetric.dist_limit_sq_eq_norm_sq_sub (h : IsSwapSymmetric x) (i : ℕ) :
    dist (x i) (vertexProduct x) ^ 2 = norm2 (x 0) ^ 2 - norm2 (vertexProduct x) ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_inner, h.inner_limit_eq_norm_sq i, h.norm_eq2 i]; ring
theorem IsSwapSymmetric.norm_limit_le2 (h : IsSwapSymmetric x) : norm2 (vertexProduct x) ≤ norm2 (x 0) := by
  nlinarith [h.dist_limit_sq_eq_norm_sq_sub 0, sq_nonneg (dist (x 0) (vertexProduct x)), normOf_nonneg (vertexProduct x), normOf_nonneg (x 0)]
theorem IsSwapSymmetric.limit_mem_of_eventually_mem (h : IsSwapSymmetric x) {C : Set X} (hC : ClosedConvexSet C) (hx : ∀ᶠ i in atTop, x i ∈ C) :
    vertexProduct x ∈ C := by
  have hq := proj_mem_and_pythagorean hC (vertexProduct x)
  rw [← h.limit_is_equidistant_center.eq_of_eventually_dist_le_radius (y := proj C (vertexProduct x)) (hx.mono fun i hi => by
    rw [← h.limit_is_equidistant_center.dist_eq i]
    nlinarith [hq.2 _ hi, sq_nonneg (dist (vertexProduct x) (proj C (vertexProduct x))),
      @dist_nonneg _ _ (proj C (vertexProduct x)) (x i), @dist_nonneg _ _ (vertexProduct x) (x i)])]
  exact hq.1
theorem inner_superlevel_closed_convex {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ pairing2 z ξ) : ClosedConvexSet {z | t ≤ pairing2 z ξ} := by
  refine ⟨isClosed_le continuous_const (by unfold pairing2 norm2; fun_prop), fun u hu v hWitness s hs => ?_, ne⟩
  have := geodesic_concave_inner ξ u v s hs
  simp only [Set.mem_setOf_eq, inner_comm _ ξ] at hu hWitness ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hu), mul_nonneg hs.1 (sub_nonneg.2 hWitness)]
theorem IsSwapSymmetric.le_inner_limit_of_eventually (h : IsSwapSymmetric x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ pairing2 (x i) ξ) :
    t ≤ pairing2 (vertexProduct x) ξ :=
  h.limit_mem_of_eventually_mem (inner_superlevel_closed_convex (let ⟨i, hi⟩ := ht.exists; ⟨x i, hi⟩)) ht
theorem IsSwapSymmetric.subsequence_symmetric_same_limit (h : IsSwapSymmetric x) (ι : ℕ ↪ ℕ) : IsSwapSymmetric (x ∘ ι) ∧ vertexProduct (x ∘ ι) = vertexProduct x := by
  have h' : IsSwapSymmetric (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by simp [hx, ι.injective.map_swap]⟩
  refine ⟨h', ?_⟩
  have hι := ι.injective.nat_tendsto_atTop
  have v1 := h'.limit_is_equidistant_center.var (vertexProduct x) _ (.of_forall fun i => (h.limit_is_equidistant_center.dist_eq (ι i)).le)
  have v2 := h.limit_is_equidistant_center.var (vertexProduct (x ∘ ι)) _ (.of_forall fun j => by
    obtain ⟨f, hf, hs, hx⟩ := h j (ι 0)
    refine (dist_eq_of_fixed_by_swap hf hx (h'.limit_is_equidistant_center.fixed_of_isometry hf ?_)).le
    filter_upwards [hι.eventually_gt_atTop j, hι.eventually_gt_atTop (ι 0)] with n h1 h2
    simp only [Function.comp_apply, hx, Equiv.swap_apply_of_ne_of_ne h1.ne' h2.ne'])
  simp only [Function.comp_apply, dist_comm (vertexProduct x)] at v1 v2
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ (vertexProduct (x ∘ ι)) (vertexProduct x)])
theorem IsSwapSymmetric.isometry_map_limit (h : IsSwapSymmetric x) {f : X → Y} (hf : Isometry f) : f (vertexProduct x) = vertexProduct (f ∘ x) :=
  (((hf.continuous.tendsto _).comp h.tendsto_average).congr fun n => isometry_iterMean hf x n).limUnder_eq.symm
theorem inner_lower_bound_nonpos_of_growth {ξ : X} {C t : ℝ} (h : ∀ n, norm2 (partialBoxSum x n) ^ 2 ≤ C * n)
    (ht : ∀ i, t ≤ pairing2 (x i) ξ) :
    t ≤ 0 := by
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (C * norm2 ξ ^ 2 / t ^ 2)
  have h2 : ∑ i ∈ Finset.range (n + 1), t ≤ _ := Finset.sum_le_sum fun i _ => ht i
  have h3 := abs_le.1 (abs_inner_le_norm_mul_norm (partialBoxSum x (n + 1)) ξ)
  have h4 := h (n + 1)
  rw [div_lt_iff₀ (by positivity)] at hn
  simp at h2 h4
  nlinarith [mul_self_le_mul_self (by positivity) (h2.trans (sum_inner_le_partial_box_sum_inner x (n + 1) ξ)),
    sq_le_sq' h3.1 h3.2, mul_le_mul_of_nonneg_right h4 (sq_nonneg (norm2 ξ)),
    mul_lt_mul_of_pos_left hn (by positivity : (0 : ℝ) < n + 1)]

private theorem IsSwapSymmetric.smul_vertex_product_box (h : IsSwapSymmetric x) (r : ℝ≥0) {y : ℕ → X}
    (hyi : ∀ i, y i = r • vertexProduct x ⊞₂ x i) : IsSwapSymmetric y ∧ vertexProduct y = (r + 1) • vertexProduct x := by
  have hy : IsSwapSymmetric y := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ => ⟨hf, hs, fun n => by
    rw [hyi, hyi, map_box_of_dist_eq hf.lipschitz hs (hf.dist_eq _ _), hs, h.limit_fixed_by_swap hf hx, hx]⟩
  refine ⟨hy, ?_⟩
  have two : ∀ z : X, (r + 1) • z = r • z ⊞₂ z := fun z => by rw [← smul_box_smul_same, one_smul]
  have ne : (r + 1 : ℝ≥0) ≠ 0 := by positivity
  have v := hy.limit_is_equidistant_center.var ((r + 1) • vertexProduct x) (dist (vertexProduct x) (x 0)) (.of_forall fun k => by
    rw [two, hyi]
    exact (dist_box_eq_of_compatible _ _ _ _).trans_eq (by rw [dist_self, zero_add, h.limit_is_equidistant_center.dist_eq]))
  have n0 : dist (vertexProduct y) (y 0) ≤ dist (vertexProduct x) (x 0) := by
    nlinarith [sq_nonneg (dist ((r + 1) • vertexProduct x) (vertexProduct y)), @dist_nonneg _ _ (vertexProduct y) (y 0),
      @dist_nonneg _ _ (vertexProduct x) (x 0)]
  have back : (r + 1)⁻¹ • vertexProduct y = vertexProduct x := h.limit_is_equidistant_center.eq_of_eventually_dist_le_radius (.of_forall fun i => by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (r + 1 : ℝ≥0))
    rw [← MetricCone.dist_smul_smul, smul_inv_smul₀ ne]
    have e2 := dist_box_eq_of_compatible (r • vertexProduct x) (x i) (r • x i) (x i)
    rw [← two, dist_self, add_zero, MetricCone.dist_smul_smul, h.limit_is_equidistant_center.dist_eq, ← hyi] at e2
    push_cast
    linarith [dist_triangle (vertexProduct y) (y i) ((r + 1) • x i), hy.limit_is_equidistant_center.dist_eq i])
  rw [← back, smul_inv_smul₀ ne]
private theorem inner_smul_box_self (b y : X) (r : ℝ≥0) : pairing2 b (r • b ⊞₂ y) = r * norm2 b ^ 2 + pairing2 b y := by
  have l := inner_box_left_of_compatible b (r • b) y
  have u1 := inner_box_left_of_compatible (r • b ⊞₂ y) (r • b) y
  have hInnerBox := inner_box_left_of_compatible y (r • b) y
  rw [inner_self, normOf_box_sq, normOf_smul, inner_smul_left2, inner_smul_right2, inner_comm (r • b ⊞₂ y) b,
    inner_comm (r • b ⊞₂ y) y] at u1
  rw [inner_smul_right2, inner_self, inner_comm y b] at hInnerBox
  rw [inner_smul_right2, inner_self] at l
  rcases eq_zero_or_pos r with h0 | hpos
  · subst h0; simp
  · nlinarith [NNReal.coe_pos.2 hpos]
private theorem dist_box_smul_succ_sq_eq (b u : X) (r : ℝ≥0) :
    dist (r • b ⊞₂ u) ((r + 1) • b) ^ 2 = norm2 u ^ 2 + norm2 b ^ 2 - 2 * pairing2 b u := by
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, normOf_smul, normOf_smul, inner_smul_left2, inner_smul_right2,
    inner_comm (r • b ⊞₂ u), inner_smul_box_self]
  push_cast; ring
private theorem IsSwapSymmetric.translated_dist_sq_lower_bound (h : IsSwapSymmetric x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    norm2 (x n) ^ 2 + norm2 y ^ 2 - 2 * pairing2 y (vertexProduct x) ≤
      dist (r • vertexProduct x ⊞₂ x n) (r • vertexProduct x ⊞₂ y) ^ 2 := by
  obtain ⟨hY, hq⟩ := h.smul_vertex_product_box r (y := fun i => r • vertexProduct x ⊞₂ x i) fun _ => rfl
  have v := (hq ▸ hY.limit_is_equidistant_center).var (r • vertexProduct x ⊞₂ y) _ (hy.mono fun j hj => by
    obtain ⟨f, hf, hs, hx⟩ := h j n
    simpa [map_box_of_dist_eq hf.lipschitz hs (hf.dist_eq _ _), hs, h.limit_fixed_by_swap hf hx, hj f hf hs hx, hx] using
      (hf.dist_eq (r • vertexProduct x ⊞₂ y) (r • vertexProduct x ⊞₂ x n)).le)
  beta_reduce at v
  rw [dist_comm ((r + 1) • vertexProduct x), dist_box_smul_succ_sq_eq, dist_box_smul_succ_sq_eq] at v
  rw [dist_comm (r • vertexProduct x ⊞₂ x n), h.norm_eq2 n, inner_comm y]
  linarith [inner_comm (x 0) (vertexProduct x), h.inner_limit_eq_norm_sq 0]
omit [MetricCone X] [MetricCone Y] in
private theorem dist_map_mid_sq_le {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm : dist u (mid u v) = 1 / 2 * dist u v := dist_left_geodesic u v ht
  have hm' : dist (mid u v) v = (1 - 1 / 2) * dist u v := dist_geodesic_right u v ht
  have hu := hc.dist_le_mul (mid u v) u
  have hWitness := hc.dist_le_mul (mid u v) v
  rw [dist_comm (mid u v) u, NNReal.coe_one, one_mul, hm] at hu
  rw [NNReal.coe_one, one_mul, hm'] at hWitness
  nlinarith [dist_mid_sq_le (c u) (c v) (c (mid u v)), @dist_nonneg _ _ (c (mid u v)) (c u),
    @dist_nonneg _ _ (c (mid u v)) (c v), @dist_nonneg _ _ u v]
section Orthogonal2
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : Orthogonal2 n n' y) (hz : Orthogonal2 n n' z)
include o hy
private theorem orthogonal_box_smul (a : ℝ≥0) : Orthogonal2 n n' (y ⊞₂ a • n) :=
  Orthogonal2.box o hy ((compatible_self_of_box_eq_zero o).smul a)
private theorem box_cancel_opposite_smul (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  rw [← (Orthogonal2.box_smul_add_and_cancel ((box_comm _ _).trans o) (orthogonal_box_smul o hy a).symm a t).1,
    Orthogonal2.field_point_ext_of_base_change (smul_box_eq_zero o a) (hy.smul_left2 a)]
include hz
private theorem box_combine_parallel_translates (a t : ℝ≥0) :
    (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← Orthogonal2.box_assoc2 (smul_box_eq_zero o t) ((orthogonal_box_smul o hy a).smul_left2 t) (hz.smul_left2 t),
    box_comm (y ⊞₂ a • n) z, ← Orthogonal2.box_assoc2 (smul_box_eq_zero o a) (hz.smul_left2 a) (hy.smul_left2 a),
    box_comm z y, (Orthogonal2.box_smul_add_and_cancel o (Orthogonal2.box o hy hz) a t).1]
end Orthogonal2

private structure AsymptoticConeMap (c : X → Y) (b : X) (b' : Y) : Prop where
  distBound2 : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  norm_eq2 : ∀ y, norm2 (c y) = norm2 y
  of_equiv2 : c b ⊞₂ b' = 0
  par : ∀ y, Orthogonal2 (c b) b' (c y)
  inner_eq_integral_mul : ∀ y, pairing2 (c y) (c b) = pairing2 y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop
    (𝓝 (dist (c y) (c z)))

namespace AsymptoticConeMap
variable {c : X → Y} {b : X} {b' : Y}
private theorem opposite_box_map_eq_zero (hc : AsymptoticConeMap c b b') : b' ⊞₂ c b = 0 :=
  (box_comm _ _).trans hc.of_equiv2
private theorem map_box_smul_base (hc : AsymptoticConeMap c b b') (y : X) (r : ℝ≥0) :
    c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [map_box_of_dist_eq hc.distBound2 hc.smul ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, hc.norm_eq2, hc.norm_eq2, hc.smul, inner_smul_right2, inner_smul_right2,
      hc.inner_eq_integral_mul])), hc.smul]
private theorem tendsto_translated_box_error_zero (hc : AsymptoticConeMap c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim := ((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)
  rw [sub_self] at lim
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => (le_abs_self _).trans (Real.abs_le_sqrt
    (y := dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2) ?_))
    (by simpa using lim.sqrt)
  have m := dist_map_mid_sq_le hc.distBound2 (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.map_box_smul_base, hc.map_box_smul_base, Orthogonal2.dist_box_eq_of_compatible (smul_box_eq_zero hc.of_equiv2 r) ((hc.par y).smul_left2 r)
    ((hc.par z).smul_left2 r), ← hc.map_box_smul_base, ← hc.map_box_smul_base] at m
  rw [← box_combine_parallel_translates hc.of_equiv2 (hc.par y) (hc.par z), ← hc.map_box_smul_base, ← hc.map_box_smul_base,
    box_comm (r • b) y, box_comm (r • b) z]
  show dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, MetricCone.dist_smul_smul]
  push_cast
  nlinarith [m]
private theorem translated_image_closure_box_mem (hc : AsymptoticConeMap c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (hWitness : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← isClosed_closure.closure_eq]
  refine map_mem_closure₂ continuous_box hu hWitness ?_
  rintro _ ⟨y, hy, t, rfl⟩ _ ⟨z, hz, s, rfl⟩
  rw [box_combine_parallel_translates hc.opposite_box_map_eq_zero (hc.par y).symm (hc.par z).symm]
  refine mem_closure_of_tendsto
    (f := fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (t + s)) • b')
    (b := atTop) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_)
      (hc.tendsto_translated_box_error_zero y z)))
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
  rw [← box_cancel_opposite_smul hc.of_equiv2 (Orthogonal2.box hc.of_equiv2 (hc.par y) (hc.par z)) (r + r) (t + s)]
  exact (dist_box_eq_of_compatible _ _ _ _).trans_eq (by rw [dist_self, add_zero])
end AsymptoticConeMap

private theorem IsSwapSymmetric.centered_sum_inner_next_nonpos (h : IsSwapSymmetric x) {c : X → Y} {b' : Y}
    (hc : AsymptoticConeMap c (vertexProduct x) b') (n : ℕ) :
    pairing2 (partialBoxSum (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  obtain ⟨𝒦, mem⟩ : ∃ 𝒦 : Set X, ∀ y, y ∈ 𝒦 ↔ ∀ᶠ j in atTop, ∀ f : X → X, Isometry f →
      (∀ (a : ℝ≥0) y, f (a • y) = a • f y) → (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y :=
    ⟨setOf _, fun _ => Iff.rfl⟩
  have hAddClosed : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz =>
    (mem _).2 ((((mem y).1 hy).and ((mem z).1 hz)).mono fun j hj f hf hs hx => by
      rw [map_box_of_dist_eq hf.lipschitz hs (hf.dist_eq _ _), hj.1 f hf hs hx, hj.2 f hf hs hx])
  refine closure_minimal (t := {w | pairing2 w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (by unfold pairing2 norm2; fun_prop) continuous_const)
    ((fun m hm => ?_ : ∀ m ≤ n, partialBoxSum (fun i => c (x i) ⊞₂ b') m ∈
      closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) n le_rfl)
  · rintro _ ⟨y, hy, t, rfl⟩
    have lim := ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.translated_dist_sq_lower_bound ((mem y).1 hy))
    rw [dist_sq_eq_norm_sq_sub_inner, hc.norm_eq2, hc.norm_eq2] at lim
    show pairing2 _ _ ≤ 0
    rw [Orthogonal2.inner_box_left_of_compatible hc.opposite_box_map_eq_zero (hc.par (x n)).symm (orthogonal_box_smul hc.opposite_box_map_eq_zero (hc.par y).symm t),
      inner_comm _ (c (x n)), Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero hc.opposite_box_map_eq_zero t) ((hc.par y).symm.smul_left2 t)
        ((hc.par (x n)).symm.smul_left2 t),
      inner_comm _ b', Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero hc.opposite_box_map_eq_zero t) ((hc.par y).symm.smul_left2 t)
        ((compatible_self_of_box_eq_zero hc.opposite_box_map_eq_zero).smul_left2 t)]
    simp only [inner_smul_right2, inner_self, (norm_inner_dist_of_box_eq_zero hc.of_equiv2).1, hc.norm_eq2, inner_comm b' (c y),
      eq_neg_of_add_eq_zero_right (hc.par y), eq_neg_of_add_eq_zero_right (hc.par (x n)), hc.inner_eq_integral_mul,
      h.inner_limit_eq_norm_sq]
    linarith
  induction m with
  | zero => exact subset_closure ⟨0, (mem _).2 (.of_forall fun j f _ hs _ => map_zero_of_commutes_smul hs),
      0, by simpa [partialBoxSum] using (hc.smul 0 0).symm⟩
  | succ m ih =>
    refine hc.translated_image_closure_box_mem (fun r => (mem _).2 (.of_forall fun j f hf hs hx => by
      rw [hs, h.limit_fixed_by_swap hf hx])) hAddClosed (ih (by omega)) (subset_closure ⟨x m, (mem _).2 ?_, 1, by
        rw [one_smul]⟩)
    filter_upwards [eventually_gt_atTop n] with j hj f hf hs hx
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
private theorem IsSwapSymmetric.centered_sum_norm_sq_le (h : IsSwapSymmetric x) {c : X → Y} {b' : Y}
    (hc : AsymptoticConeMap c (vertexProduct x) b') (n : ℕ) :
    norm2 (partialBoxSum (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (vertexProduct x) ^ 2 := by
  induction n with
  | zero => simp [partialBoxSum]
  | succ n ih =>
    have pu := hc.par (x n)
    unfold Orthogonal2 at pu
    rw [hc.inner_eq_integral_mul, h.inner_limit_eq_norm_sq] at pu
    show norm2 (partialBoxSum (fun i => c (x i) ⊞₂ b') n ⊞₂ (c (x n) ⊞₂ b')) ^ 2 ≤ _
    rw [normOf_box_sq, normOf_box_sq, hc.norm_eq2, (norm_inner_dist_of_box_eq_zero hc.of_equiv2).1, hc.norm_eq2, h.dist_limit_sq_eq_norm_sq_sub 0,
      h.norm_eq2 n]
    push_cast
    rw [h.dist_limit_sq_eq_norm_sq_sub 0] at ih
    linarith [h.centered_sum_inner_next_nonpos hc n]
end Cone
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}
theorem compatible_set_closed {n n' : M.F} (h : Filtration2.IsOpposite n n') : ClosedConvexSet {z | Filtration2.CancelsOnSteps n n' z} :=
  h.compatible_set_closed
theorem inner_nonneg_closed_convex (u : M.F) : ClosedConvexSet {z | 0 ≤ pairing2 z u} :=
  inner_superlevel_closed_convex ⟨0, by simp⟩
theorem IsSwapSymmetric.centered_filtration_sum_norm_sq_le {H : ℕ → M.F} (h : IsSwapSymmetric H) {c : FiniteRankModel.DimensionPreservingMap M N} {b' : N.F}
    (hc : FiniteRankModel.AsymptoticCompatibility c (vertexProduct H) b')
    (n : ℕ) : norm2 (partialBoxSum (fun i => c.toFiltration3 (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (vertexProduct H) ^ 2 :=
  h.centered_sum_norm_sq_le ⟨c.lipschitz_one_transfer, c.transfer_smul, c.normOf_transfer, hc.of_equiv2,
    fun y => hc.of_equiv2.compatible_iff_params_ok.1 (hc.eval_pairing_cancels y), hc.inner_eq_integral_mul, hc.dist_eq⟩ n
end AuxiliaryTheory.PrimeCoordinates
