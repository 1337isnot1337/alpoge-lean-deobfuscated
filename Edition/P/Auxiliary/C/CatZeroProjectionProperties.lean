/- Reading edition
Proves standard properties of nearest-point projections and barycenters in complete CAT(0)
spaces, including 1-Lipschitz bounds, isometry equivariance, monotone limits, fixed points
of isometric group actions, and barycenter contraction.
-/

module

public import P.Auxiliary.C.CatZeroProjectionsAndBarycentersPart3
import P.Auxiliary.F.FixedPointsOfBoundedIsometryActions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

theorem proj_mem_and_pythagorean {K : Set X} (h : ClosedConvexSet K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  WeightedAverage.proj_mem_and_pythagorean h x
theorem proj_mem {K : Set X} (h : ClosedConvexSet K) (x : X) : proj K x ∈ K :=
  WeightedAverage.proj_mem h x
theorem barycenter_variance_le [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (z : X) :
    dist z (weightedBarycenter s w x) ^ 2 + ∑ i ∈ s, w i * dist (weightedBarycenter s w x) (x i) ^ 2 ≤
      ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  WeightedAverage.barycenter_variance_le s w x h0 h1 z
theorem dist_proj_le {K : Set X} (h : ClosedConvexSet K) (x : X) {y : X} (hy : y ∈ K) :
    dist x (proj K x) ≤ dist x y :=
  WeightedAverage.dist_proj_le h x hy
theorem eq_proj_of_dist_le {K : Set X} (h : ClosedConvexSet K) {x p : X} (hp : p ∈ K)
    (hd : dist x p ≤ dist x (proj K x)) : p = proj K x :=
  WeightedAverage.eq_proj_of_dist_le h hp hd
theorem proj_eq_self {K : Set X} (h : ClosedConvexSet K) {x : X} (hx : x ∈ K) : proj K x = x :=
  WeightedAverage.proj_eq_self h hx
theorem proj_eq_of_subset_of_proj_mem {K K' : Set X} (h : ClosedConvexSet K) (h' : ClosedConvexSet K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  WeightedAverage.proj_eq_of_subset_of_proj_mem h h' hs hx
theorem isometry_proj {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : ClosedConvexSet K) (x : X) : f (proj K x) = proj (f '' K) (f x) :=
  WeightedAverage.isometry_proj hf h x
theorem lipschitz_proj {K : Set X} (h : ClosedConvexSet K) : LipschitzWith 1 (proj K) :=
  WeightedAverage.lipschitz_proj h
theorem exists_fixedPoint_of_bounded_orbit {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x : X) (r : ℝ)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  WeightedAverage.exists_fixedPoint_of_bounded_orbit x r h
theorem closed_convex_set_fixed_points2 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : ClosedConvexSet (MulAction.fixedPoints G X) :=
  WeightedAverage.closed_convex_set_fixed_points2 h
theorem tendsto_proj_iInter {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, ClosedConvexSet (K n)) (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  WeightedAverage.tendsto_proj_iInter h hK ne x
theorem closedConvex_and_tendsto_proj_iUnion {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, ClosedConvexSet (K n)) (hK : Monotone K) (x : X) : ClosedConvexSet (closure (⋃ n, K n)) ∧
      Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) :=
  ⟨WeightedAverage.closedConvex_closure_iUnion h hK, WeightedAverage.closedConvex_and_tendsto_proj_iUnion h hK x⟩
theorem exists_fixedPoint_mem_of_orbit_subset {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K : Set X}
    (hK : ClosedConvexSet K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  WeightedAverage.exists_fixedPoint_mem_of_orbit_subset hK x r hx h
section WeightedSums
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
theorem barycenter_mem {K : Set X} (hK : ClosedConvexSet K) (hx : ∀ i ∈ s, x i ∈ K) : weightedBarycenter s w x ∈ K :=
  WeightedAverage.barycenter_mem s w x h0 h1 hK hx
theorem isometry_barycenter {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) : f (weightedBarycenter s w x) = weightedBarycenter s w fun i => f (x i) :=
  WeightedAverage.isometry_barycenter s w x h0 h1 hf
theorem dist_barycenter_le (y : ι → X) :
    dist (weightedBarycenter s w x) (weightedBarycenter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) :=
  WeightedAverage.dist_barycenter_le s w x h0 h1 y
theorem barycenter_reindex {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    weightedBarycenter t (fun k => w (e k)) (fun k => x (e k)) = weightedBarycenter s w x :=
  WeightedAverage.barycenter_reindex s w x h0 h1 t e he
end WeightedSums
theorem orbit_barycenter_eq_proj_fixedPoints [Nonempty X] {G : Type*} [Group G] [Fintype G] [MulAction G X]
    [IsIsometricSMul G X] (y : X) :
    weightedBarycenter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y :=
  WeightedAverage.orbit_barycenter_eq_proj_fixedPoints y
end CompleteCATZeroSpace

end AuxiliaryTheory
