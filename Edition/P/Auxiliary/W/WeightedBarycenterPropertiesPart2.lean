/- Reading edition
Proves the weighted barycenter minimizes weighted squared distance with a variance bound
and is unique. It lies in convex sets containing the points, commutes with isometries and
reindexing, and is Lipschitz.
-/

module

public import P.Auxiliary.M.MetricProjectionOntoConvexSets
import P.Auxiliary.C.CatZeroProductsAndRescaling

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CompleteCATZeroSpace.WeightedAverage
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

section WeightedSums
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem barycenter_variance_le (z : X) : dist z (weightedBarycenter s w x) ^ 2 + ∑ i ∈ s, w i * dist (weightedBarycenter s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  (exists_weighted_barycenter s w x).choose_spec h0 h1 z

theorem barycenter_variance_le_any (z : X) :
    ∑ i ∈ s, w i * dist (weightedBarycenter s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  linarith [barycenter_variance_le s w x h0 h1 z, sq_nonneg (dist z (weightedBarycenter s w x))]

theorem eq_barycenter_of_variance_le {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (weightedBarycenter s w x) (x i) ^ 2) :
    b = weightedBarycenter s w x :=
  eq_of_dist_sq_nonpos (by linarith [barycenter_variance_le s w x h0 h1 b])

theorem barycenter_mem {K : Set X} (hK : ClosedConvexSet K) (hx : ∀ i ∈ s, x i ∈ K) : weightedBarycenter s w x ∈ K := by
  have hp := proj_mem_and_pythagorean hK (weightedBarycenter s w x)
  have h : proj K (weightedBarycenter s w x) = weightedBarycenter s w x := by
    refine eq_barycenter_of_variance_le s w x h0 h1 (Finset.sum_le_sum fun i hi => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (h0 i hi)
    linarith [hp.2 (x i) (hx i hi), sq_nonneg (dist (weightedBarycenter s w x) (proj K (weightedBarycenter s w x)))]
  rw [← h]
  exact hp.1

theorem isometry_barycenter {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) :
    f (weightedBarycenter s w x) = weightedBarycenter s w fun i => f (x i) := by
  obtain ⟨c, hc⟩ := barycenter_mem s w (fun i => f (x i)) h0 h1 (closed_convex_set_range_of_isometry hf) fun i _ => ⟨x i, rfl⟩
  refine eq_barycenter_of_variance_le s w _ h0 h1 ?_
  rw [← hc]
  simp only [hf.dist_eq]
  exact barycenter_variance_le_any s w x h0 h1 c

theorem dist_barycenter_le (y : ι → X) :
    dist (weightedBarycenter s w x) (weightedBarycenter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  have hx := barycenter_variance_le s w x h0 h1 (weightedBarycenter s w y)
  have hy := barycenter_variance_le s w y h0 h1 (weightedBarycenter s w x)
  have key : ∑ i ∈ s, w i * (dist (weightedBarycenter s w y) (x i) ^ 2 + dist (weightedBarycenter s w x) (y i) ^ 2 -
      dist (weightedBarycenter s w x) (x i) ^ 2 - dist (weightedBarycenter s w y) (y i) ^ 2) ≤
      ∑ i ∈ s, w i * (2 * dist (weightedBarycenter s w x) (weightedBarycenter s w y) * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (by linarith [normalize_to_quadric (weightedBarycenter s w x) (weightedBarycenter s w y) (x i) (y i)]) (h0 i hi)
  have hr : ∑ i ∈ s, w i * (2 * dist (weightedBarycenter s w x) (weightedBarycenter s w y) * dist (x i) (y i)) =
      2 * dist (weightedBarycenter s w x) (weightedBarycenter s w y) * ∑ i ∈ s, w i * dist (x i) (y i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key
  rw [dist_comm (weightedBarycenter s w y)] at hx
  refine le_of_two_mul_sq_le (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  linarith

theorem barycenter_reindex {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    weightedBarycenter t (fun k => w (e k)) (fun k => x (e k)) = weightedBarycenter s w x := by
  have hWeightCompNonneg : ∀ k ∈ t, 0 ≤ w (e k) := fun k hk => h0 _ ((he k).1 hk)
  have hWeightCompSumOne : ∑ k ∈ t, w (e k) = 1 := by
    rw [← h1]
    exact Finset.sum_equiv e he fun _ _ => rfl
  have hs : ∀ z : X, ∑ k ∈ t, w (e k) * dist z (x (e k)) ^ 2 = ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
    fun z => Finset.sum_equiv e he fun _ _ => rfl
  refine eq_barycenter_of_variance_le s w x h0 h1 ?_
  rw [← hs, ← hs]
  exact barycenter_variance_le_any t (fun k => w (e k)) (fun k => x (e k)) hWeightCompNonneg hWeightCompSumOne (weightedBarycenter s w x)

end WeightedSums

end AuxiliaryTheory.CompleteCATZeroSpace.WeightedAverage
