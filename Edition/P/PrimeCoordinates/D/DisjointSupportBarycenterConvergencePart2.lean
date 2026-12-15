/- Reading edition
To reorder a box sum in a flat subcone, pair it with any point of that
subcone. Flatness turns the pairing into a sum of real numbers, which is
unchanged by a permutation. Both folds remain in the subcone, so testing
against each of them gives squared distance zero. The later estimates
show that uniform barycenters of a bounded sequence with separated support
converge to the common projection.
-/

module

public import P.Analytic.L.LibraryRootAggregator

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.RenamingInvariance
open MetricCone CompleteCATZeroSpace
section Space
variable {X : Type} [MetricSpace X] [CompleteCATZeroSpace X]
theorem proj_closure_mem_of_dist_le {D L : Set X} (hC : ClosedConvexSet (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  set q := proj (closure D) u
  have hq := proj_mem_and_pythagorean hC u
  rw [← hL.closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hn : {z | dist u z ^ 2 < dist u q ^ 2 + ε ^ 2} ∈ 𝓝 q :=
    (isOpen_lt ((continuous_const.dist continuous_id).pow 2) continuous_const).mem_nhds
      (lt_add_of_pos_right _ (pow_pos hε 2))
  obtain ⟨y, hy, hyInSet⟩ := mem_closure_iff_nhds.1 hq.1 _ hn
  obtain ⟨y', hyPrimeMem, hyPrimeApprox, hle⟩ := h y hyInSet
  refine ⟨y', hyPrimeApprox, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  have hy2 : dist u y ^ 2 < dist u q ^ 2 + ε ^ 2 := hy
  linarith [hq.2 y' (subset_closure hyPrimeMem), pow_le_pow_left₀ dist_nonneg hle 2]
end Space
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]
theorem dist_proj_sq_eq_norm_sq_sub {K : Set X} (h : ClosedConvexSet K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = norm2 z ^ 2 - norm2 (proj K z) ^ 2 := by
  linarith [dist_sq_eq_norm_sq_sub_inner z (proj K z), (inner_proj_cone h hs z).1]
theorem foldr_box_mem {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a t ih => exact hb a (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))
private theorem gram_foldr_eq_sum_of_flatSubcone {K : Set X} (h : FlatSubcone K) {z : X} (hz : z ∈ K) :
    ∀ {l : List X}, (∀ x ∈ l, x ∈ K) → pairing2 z (l.foldr (· ⊞₂ ·) 0) = (l.map (pairing2 z)).sum
  | [], _ => by simp
  | a :: t, hl => by
    have ht : ∀ x ∈ t, x ∈ K := fun x hx => hl x (by simp [hx])
    rw [List.foldr_cons, h.add _ (hl a (by simp)) _ (foldr_box_mem h.zero h.box ht) _ hz,
      gram_foldr_eq_sum_of_flatSubcone h hz ht, List.map_cons, List.sum_cons]
theorem foldr_box_add_eq_of_perm {K : Set X} (h : FlatSubcone K) {l l' : List X} (e : l.Perm l')
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  have hl' : ∀ x ∈ l', x ∈ K := fun x hx => hl x (e.mem_iff.2 hx)
  set a := l.foldr (· ⊞₂ ·) 0; set b := l'.foldr (· ⊞₂ ·) 0
  have hs : ∀ z ∈ K, pairing2 z a = pairing2 z b := fun z hz => by
    rw [gram_foldr_eq_sum_of_flatSubcone h hz hl, gram_foldr_eq_sum_of_flatSubcone h hz hl', (e.map _).sum_eq]
  have ha := hs a (foldr_box_mem h.zero h.box hl); have hb := hs b (foldr_box_mem h.zero h.box hl')
  simp only [pairing2, dist_self, dist_comm b a] at ha hb
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
def IsSeparatedSupport (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, ClosedConvexSet K ∧
  (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧ (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p
variable {x : ℕ → X} {p : X} {r : ℝ}
theorem IsSeparatedSupport.dist_le2 (h : IsSeparatedSupport x p) (hr : ∀ i, norm2 (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, hp⟩ := h i i
  have h' := hp ▸ dist_proj_sq_eq_norm_sq_sub hK hs (x i)
  nlinarith [hr i, sq_nonneg (norm2 p), dist_nonneg (x := x i) (y := p), normOf_nonneg (x i)]
theorem IsSeparatedSupport.mean2 (h : IsSeparatedSupport x p) (hr : ∀ i, norm2 (x i) ≤ r) (n : ℕ) :
    dist (runningMean x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine dist_iterMean_sq_le_div n (fun i _ => h.dist_le2 hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hmem, hp⟩ := h (i + 1) (i + 1)
  have h' := hp ▸ (proj_mem_and_pythagorean hK (x (i + 1))).2 _
    (iterMean_mem_convex (n := i) hK.convex fun j hj => hmem j (by omega) (by omega))
  simp only [dist_comm] at h' ⊢
  linarith
variable [Nonempty X]
private abbrev uniformBarycenter (N : ℕ) (y : ℕ → X) : X :=
  weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) y
private theorem IsSeparatedSupport.gram_average_le_add_div (h : IsSeparatedSupport x p) (hr : ∀ i, norm2 (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N)
    (w0 : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ))
    (hWLowerBound : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1) :
    pairing2 (x i) (uniformBarycenter N x) ≤ pairing2 p (uniformBarycenter N x) + r ^ 2 / (N + 1) := by
  obtain ⟨K, hK, hs, hmem, e⟩ := h N i
  have hy := barycenter_mem _ _ (Function.update x i p) w0 hWLowerBound hK fun j hj => by
    by_cases hji : j = i
    · subst hji; simpa [← e] using proj_mem hK (x j)
    · simpa [hji] using hmem j (by simp at hj; omega) hji
  have hd := dist_barycenter_le _ _ x w0 hWLowerBound (Function.update x i p)
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp; omega),
    Function.update_self] at hd
  have hpi := e ▸ (inner_proj_cone hK hs (x i)).2 _ hy
  have hm := mul_le_mul (h.dist_le2 hr i) (hd.trans (mul_le_mul_of_nonneg_left (h.dist_le2 hr i)
    (by positivity))) dist_nonneg ((normOf_nonneg _).trans (hr 0))
  have : r * (1 / (N + 1) * r) = r ^ 2 / (N + 1) := by ring
  linarith [inner_four_point_le (x i) p (uniformBarycenter N x) (uniformBarycenter N (Function.update x i p))]
theorem IsSeparatedSupport.dist_uniform_barycenter_sq_le (h : IsSeparatedSupport x p) (hr : ∀ i, norm2 (x i) ≤ r) (N : ℕ) :
    dist (weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤
      2 * r ^ 2 / (N + 1) := by
  have w0 : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have hWLowerBound : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  obtain ⟨lo, hb⟩ := inner_barycenter_bounds _ _ x w0 hWLowerBound
  set β := weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have avg : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, hWLowerBound, one_mul]
  have up : norm2 β ^ 2 ≤ pairing2 p β + r ^ 2 / (N + 1) := hb ▸ avg (pairing2 p β + _) ▸ Finset.sum_le_sum
    fun i hi => mul_le_mul_of_nonneg_left (h.gram_average_le_add_div hr N (by simp at hi; omega) w0 hWLowerBound) (w0 i hi)
  have down : norm2 p ^ 2 ≤ pairing2 β p := le_trans (le_of_eq (avg (norm2 p ^ 2) ▸ Finset.sum_congr rfl
    fun i _ => by obtain ⟨K, hK, hs, -, e⟩ := h N i; rw [← e, (inner_proj_cone hK hs (x i)).1])) (lo p)
  have hRatioNonneg : 0 ≤ r ^ 2 / (N + 1) := by positivity
  rw [dist_sq_eq_norm_sq_sub_inner, inner_comm p β] at *
  linarith [show 2 * r ^ 2 / (N + 1) = 2 * (r ^ 2 / (N + 1)) by ring]
theorem IsSeparatedSupport.tendsto_uniform_barycenter (h : IsSeparatedSupport x p) (hr : ∀ i, norm2 (x i) ≤ r) :
    Tendsto (fun N : ℕ => weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop
      (𝓝 p) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun N => Real.le_sqrt_of_sq_le (h.dist_uniform_barycenter_sq_le hr N)) ?_)
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
  simpa [div_eq_mul_inv] using this
end AuxiliaryTheory.PrimeCoordinates.RenamingInvariance
