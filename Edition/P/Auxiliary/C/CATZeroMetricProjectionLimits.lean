/- Reading edition
Proves complete CAT(0) proj uniqueness, isometry equivariance, and 1-Lipschitzness.
Shows limits for bounded-distance antitone nets and monotone nets to union closure.
-/

module

public import P.Auxiliary.C.CATZeroProjectionsAndBarycenters

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CompleteCATZeroSpace.MetricProjection
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

theorem proj_mem_and_pythagorean {K : Set X} (h : NonemptyClosedConvexSet K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  (exists_projection K x).choose_spec h

theorem proj_mem {K : Set X} (h : NonemptyClosedConvexSet K) (x : X) : proj K x ∈ K := (proj_mem_and_pythagorean h x).1

theorem dist_proj_le {K : Set X} (h : NonemptyClosedConvexSet K) (x : X) {y : X} (hy : y ∈ K) : dist x (proj K x) ≤ dist x y := by
  refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  linarith [(proj_mem_and_pythagorean h x).2 y hy, sq_nonneg (dist (proj K x) y)]

omit [CompleteCATZeroSpace X] in
theorem eq_of_dist_sq_nonpos {x y : X} (h : dist x y ^ 2 ≤ 0) : x = y :=
  eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem eq_proj_of_dist_le {K : Set X} (h : NonemptyClosedConvexSet K) {x p : X} (hp : p ∈ K) (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x := by
  refine (eq_of_dist_sq_nonpos ?_).symm
  linarith [(proj_mem_and_pythagorean h x).2 p hp, pow_le_pow_left₀ dist_nonneg hd 2]

theorem proj_eq_self {K : Set X} (h : NonemptyClosedConvexSet K) {x : X} (hx : x ∈ K) : proj K x = x :=
  (eq_proj_of_dist_le h hx (by rw [dist_self]; exact dist_nonneg)).symm

theorem proj_eq_of_subset_of_proj_mem {K K' : Set X} (h : NonemptyClosedConvexSet K) (h' : NonemptyClosedConvexSet K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  (eq_proj_of_dist_le h hx (dist_proj_le h' x (hs (proj_mem h x)))).symm

theorem closedConvex_isometry_image {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : NonemptyClosedConvexSet K) : NonemptyClosedConvexSet (f '' K) := by
  refine ⟨hf.isClosedEmbedding.isClosedMap K h.closed, ?_, h.ne.image f⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht
  exact ⟨interp x y t, h.convex x hx y hy t ht, isometry_map_geodesic hf x y ht⟩

theorem isometry_proj {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : NonemptyClosedConvexSet K) (x : X) : f (proj K x) = proj (f '' K) (f x) := by
  have h' := closedConvex_isometry_image hf h
  refine eq_proj_of_dist_le h' ⟨_, proj_mem h x, rfl⟩ ?_
  obtain ⟨y, hy, hy'⟩ := proj_mem h' (f x)
  rw [← hy', hf.dist_eq, hf.dist_eq]
  exact dist_proj_le h x hy

theorem le_of_two_mul_sq_le {d r : ℝ} (hr : 0 ≤ r) (h : 2 * d ^ 2 ≤ 2 * d * r) : d ≤ r := by
  by_contra hlt
  have hlt := not_le.1 hlt
  nlinarith

theorem lipschitz_proj {K : Set X} (h : NonemptyClosedConvexSet K) : LipschitzWith 1 (proj K) := by
  refine LipschitzWith.mk_one fun x y => le_of_two_mul_sq_le dist_nonneg ?_
  have h₁ := (proj_mem_and_pythagorean h x).2 _ (proj_mem h y)
  have h₂ := (proj_mem_and_pythagorean h y).2 _ (proj_mem h x)
  have h₃ := four_point_cauchy_schwarz_inequality x y (proj K x) (proj K y)
  rw [dist_comm (proj K y) (proj K x)] at h₂
  linarith

section Limits
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

theorem exists_limit_of_dist_sq_le_abs_sub {p : ι → X} {a : ι → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (h : ∀ N n, N ≤ n → dist (p n) (p N) ^ 2 ≤ |a n - a N|) : ∃ q, Tendsto p atTop (𝓝 q) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  exact (h N n hn).trans_lt (by simpa [Real.dist_eq] using hN n hn)

theorem exists_limit_antitone_proj_of_bdd {K : ι → Set X} (h : ∀ n, NonemptyClosedConvexSet (K n)) (hK : Antitone K) {x : X} {r : ℝ}
    (hr : ∀ n, dist x (proj (K n) x) ≤ r) :
    ∃ q ∈ ⋂ n, K n, dist x q ≤ r ∧ Tendsto (fun n => proj (K n) x) atTop (𝓝 q) := by
  have hspec : ∀ N n, N ≤ n → dist x (proj (K N) x) ^ 2 + dist (proj (K N) x) (proj (K n) x) ^ 2 ≤
      dist x (proj (K n) x) ^ 2 := fun N n hn => (proj_mem_and_pythagorean (h N) x).2 _ (hK hn (proj_mem (h n) x))
  have hmono : Monotone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddAbove (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨r ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hr n) 2⟩
  obtain ⟨q, hq⟩ := exists_limit_of_dist_sq_le_abs_sub (p := fun n => proj (K n) x) (tendsto_atTop_ciSup hmono hbdd)
    fun N n hn => le_trans (by rw [dist_comm]; linarith [hspec N n hn]) (le_abs_self _)
  refine ⟨q, Set.mem_iInter.2 fun N => ?_, le_of_tendsto' (tendsto_const_nhds.dist hq) hr, hq⟩
  exact (h N).closed.mem_of_tendsto hq (eventually_atTop.2 ⟨N, fun n hn => hK hn (proj_mem (h n) x)⟩)

theorem tendsto_proj_iInter {K : ι → Set X} (h : ∀ n, NonemptyClosedConvexSet (K n)) (hK : Antitone K)
    (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) := by
  have hc := NonemptyClosedConvexSet.iInter2 h ne
  obtain ⟨q, hq, hd, ht⟩ := exists_limit_antitone_proj_of_bdd h hK (x := x) (r := dist x (proj (⋂ n, K n) x))
    fun n => dist_proj_le (h n) x (Set.mem_iInter.1 (proj_mem hc x) n)
  rwa [← eq_proj_of_dist_le hc hq hd]

theorem closedConvex_closure_iUnion {K : ι → Set X} (h : ∀ n, NonemptyClosedConvexSet (K n)) (hK : Monotone K) :
    NonemptyClosedConvexSet (closure (⋃ n, K n)) := by
  refine ⟨isClosed_closure, isGeodesicConvex.closure2 fun y hy z hz t ht => ?_, Set.Nonempty.closure ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
    exact Set.mem_iUnion.2 ⟨n ⊔ k, (h _).convex y (hK le_sup_left hn) z (hK le_sup_right hk) t ht⟩
  · obtain ⟨n⟩ := ‹Nonempty ι›
    exact (h n).ne.mono (Set.subset_iUnion K n)

theorem tendsto_proj_closure_iUnion {K : ι → Set X} (h : ∀ n, NonemptyClosedConvexSet (K n)) (hK : Monotone K) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) := by
  have hc := closedConvex_closure_iUnion h hK
  have hspec : ∀ N n, N ≤ n → dist x (proj (K n) x) ^ 2 + dist (proj (K n) x) (proj (K N) x) ^ 2 ≤
      dist x (proj (K N) x) ^ 2 := fun N n hn => (proj_mem_and_pythagorean (h n) x).2 _ (hK hn (proj_mem (h N) x))
  have hanti : Antitone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddBelow (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  obtain ⟨q, hq⟩ := exists_limit_of_dist_sq_le_abs_sub (p := fun n => proj (K n) x) (tendsto_atTop_ciInf hanti hbdd)
    fun N n hn => le_trans (by linarith [hspec N n hn]) (neg_le_abs _)
  have hqMemClosure : q ∈ closure (⋃ n, K n) :=
    mem_closure_of_tendsto hq (.of_forall fun n => Set.mem_iUnion.2 ⟨n, proj_mem (h n) x⟩)
  have hUnionSubsetDist : (⋃ n, K n) ⊆ {y | dist x q ≤ dist x y} := fun y hy => by
    obtain ⟨N, hN⟩ := Set.mem_iUnion.1 hy
    exact le_of_tendsto (tendsto_const_nhds.dist hq)
      (eventually_atTop.2 ⟨N, fun n hn => dist_proj_le (h n) x (hK hn hN)⟩)
  have hDistSetClosed : IsClosed {y | dist x q ≤ dist x y} := isClosed_le continuous_const (by fun_prop)
  rwa [← eq_proj_of_dist_le hc hqMemClosure (closure_minimal hUnionSubsetDist hDistSetClosed (proj_mem hc x))]

end Limits

end AuxiliaryTheory.CompleteCATZeroSpace.MetricProjection
