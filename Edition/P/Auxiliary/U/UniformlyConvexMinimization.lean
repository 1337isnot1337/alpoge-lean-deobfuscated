/- Reading edition
Defines uniformly convex functions on CAT(0) spaces and shows they attain minima on closed
convex sets with quadratic growth. Deduces existence of projections and weighted
barycenters.
-/

module

public import P.Auxiliary.C.CATZeroGeodesicInterpolationPart2

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CompleteCATZeroSpace.WeightedAverage
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

def IsUniformlyConvex (f : X → ℝ) : Prop := ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1,
  f (interp x y t) ≤ (1 - t) * f x + t * f y - t * (1 - t) * dist x y ^ 2

theorem IsUniformlyConvex.minimizer_add_dist_sq_le {K : Set X} (hK : isGeodesicConvex K) {f : X → ℝ} (hf : IsUniformlyConvex f) {p : X}
    (hp : p ∈ K) (hBelowFind : ∀ y ∈ K, f p ≤ f y) {y : X} (hy : y ∈ K) :
    f p + dist p y ^ 2 ≤ f y := by
  have hc : Tendsto (fun t : ℝ => f p + (1 - t) * dist p y ^ 2) (𝓝[>] 0) (𝓝 (f p + dist p y ^ 2)) :=
    by simpa using ((by fun_prop : Continuous fun t : ℝ => f p + (1 - t) * dist p y ^ 2).tendsto
      0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hc ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hI := Set.Ioc_subset_Icc_self ht
  nlinarith [hBelowFind _ (hK p hp y hy t hI), hf p y t hI, ht.1]

theorem IsUniformlyConvex.dist_le2 {K : Set X} (hK : isGeodesicConvex K) {f : X → ℝ} (hf : IsUniformlyConvex f) {m ε : ℝ}
    (hε : 0 ≤ ε) (hm : ∀ y ∈ K, m ≤ f y) {y z : X} (hy : y ∈ K) (hz : z ∈ K)
    (hfy : f y ≤ m + ε ^ 2) (hfz : f z ≤ m + ε ^ 2) : dist y z ≤ 2 * ε := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  nlinarith [hm _ (hK y hy z hz _ h12), hf y z _ h12, dist_nonneg (x := y) (y := z)]

theorem IsUniformlyConvex.exists_minimizer {K : Set X} (hK : ClosedConvexSet K) {f : X → ℝ} (hf : IsUniformlyConvex f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) : ∃ p ∈ K, ∀ y ∈ K, f p ≤ f y := by
  set m := sInf (f '' K)
  have hbdd : BddBelow (f '' K) := ⟨0, by rintro _ ⟨y, -, rfl⟩; exact h0 y⟩
  have hMLeOnK : ∀ y ∈ K, m ≤ f y := fun y hy => csInf_le hbdd (Set.mem_image_of_mem f hy)
  obtain ⟨u, hanti, hlim, hmem⟩ := exists_seq_tendsto_sInf (hK.ne.image f) hbdd
  choose y hMembership4 hyf using hmem
  have hs : ∀ N, m + √(u N - m) ^ 2 = u N := fun N => by
    rw [Real.sq_sqrt (by rw [← hyf]; linarith [hMLeOnK _ (hMembership4 N)])]; ring
  have hYCauchy : CauchySeq y := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √(u N - m)) (fun a b N ha hb => ?_) ?_
    · exact hf.dist_le2 hK.convex (Real.sqrt_nonneg _) hMLeOnK (hMembership4 a) (hMembership4 b)
        (by rw [hs, hyf]; exact hanti ha) (by rw [hs, hyf]; exact hanti hb)
    · simpa [m] using ((hlim.sub_const m).sqrt).const_mul 2
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hYCauchy
  have hpf : ∀ N, f p ≤ u N := fun N => (hl _).mem_of_tendsto hp
    (eventually_atTop.2 ⟨N, fun k hk => (hyf k).le.trans (hanti hk)⟩)
  exact ⟨p, hK.closed.mem_of_tendsto hp (.of_forall hMembership4),
    fun z hz => (ge_of_tendsto' hlim hpf).trans (hMLeOnK z hz)⟩

theorem IsUniformlyConvex.exists_strict_minimizer {K : Set X} (hK : ClosedConvexSet K) {f : X → ℝ} (hf : IsUniformlyConvex f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) :
    ∃ p ∈ K, ∀ y ∈ K, f p + dist p y ^ 2 ≤ f y := by
  obtain ⟨p, hp, hBelowFind⟩ := hf.exists_minimizer hK hl h0
  exact ⟨p, hp, fun y hy => hf.minimizer_add_dist_sq_le hK.convex hp hBelowFind hy⟩

theorem exists_projection (K : Set X) (x : X) : ∃ p : X, ClosedConvexSet K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  by_cases hK : ClosedConvexSet K
  · obtain ⟨p, hp, h⟩ := IsUniformlyConvex.exists_strict_minimizer hK (f := fun z => dist x z ^ 2)
      (fun y z t ht => dist_sq_interp_le y z x ht) (fun c => isClosed_le (by fun_prop) continuous_const)
      fun _ => by positivity
    exact ⟨p, fun _ => ⟨hp, h⟩⟩
  · exact ⟨x, fun h => absurd h hK⟩

theorem isUniformlyConvex_weighted_dist_sq {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : IsUniformlyConvex fun z => ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  intro y z t ht
  calc ∑ i ∈ s, w i * dist (interp y z t) (x i) ^ 2
      ≤ ∑ i ∈ s, w i * ((1 - t) * dist y (x i) ^ 2 + t * dist z (x i) ^ 2
        - t * (1 - t) * dist y z ^ 2) := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (by simpa only [dist_comm (x i)] using dist_sq_interp_le y z (x i) ht)
            (h0 i hi)
    _ = _ := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_left_comm (w _), ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]

theorem exists_weighted_barycenter {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  by_cases hw : (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1
  · obtain ⟨b, -, hb⟩ := (isUniformlyConvex_weighted_dist_sq s w x hw.1 hw.2).exists_strict_minimizer ClosedConvexSet.univ2
      (fun c => isClosed_le (by fun_prop) continuous_const)
      fun y => Finset.sum_nonneg fun i hi => mul_nonneg (hw.1 i hi) (by positivity)
    refine ⟨b, fun _ _ z => ?_⟩
    have h := hb z trivial
    simp only [dist_comm b z] at h
    linarith
  · exact ⟨Classical.arbitrary X, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩

end AuxiliaryTheory.CompleteCATZeroSpace.WeightedAverage
