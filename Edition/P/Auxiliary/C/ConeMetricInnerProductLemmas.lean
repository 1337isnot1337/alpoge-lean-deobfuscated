/- Reading edition
For metric cones with nonnegative scaling and a box operation, develops the distance-based
inner product, proving symmetry, a Cauchy–Schwarz bound, continuity, geodesic formulas,
projection characterizations and barycenter inequalities.
-/

module

public import P.Auxiliary.C.ConeMetricSpacesAndBoxSumsPart2
public import P.Auxiliary.C.CATZeroRunningMeanEstimates
import P.Auxiliary.C.ConeProjectionsAndBarycenters

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]
section Metric
omit [CompleteCATZeroSpace X]
theorem dist_smul_smul (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y :=
  MetricCone.dist_smul_smul2 a x y
@[simp] theorem zero_smul2 (x : X) : (0 : ℝ≥0) • x = 0 := MetricCone.zero_smul' x
@[simp] theorem smul_zero2 (a : ℝ≥0) : a • (0 : X) = 0 := MetricCone2.smul_zero2 a
theorem normOf_nonneg (x : X) : 0 ≤ norm2 x := MetricCone2.normOf_nonneg x
@[simp] theorem normOf_zero : norm2 (0 : X) = 0 := MetricCone2.normOf_zero
theorem normOf_eq_zero {x : X} : norm2 x = 0 ↔ x = 0 := dist_eq_zero
theorem normOf_smul (a : ℝ≥0) (x : X) : norm2 (a • x) = a * norm2 x := MetricCone2.normOf_smul a x
theorem inner_comm (x y : X) : pairing2 x y = pairing2 y x := MetricCone2.inner_comm x y
theorem inner_self (x : X) : pairing2 x x = norm2 x ^ 2 := MetricCone2.inner_self x
@[simp] theorem inner_zero_right2 (x : X) : pairing2 x 0 = 0 := MetricCone2.inner_zero_right2 x
@[simp] theorem gram_zero_left4 (x : X) : pairing2 0 x = 0 := MetricCone2.gram_zero_left4 x
theorem dist_sq_eq_norm_sq_sub_inner (x y : X) : dist x y ^ 2 = norm2 x ^ 2 + norm2 y ^ 2 - 2 * pairing2 x y :=
  MetricCone2.dist_sq_eq_norm_sq_sub_inner x y
theorem abs_inner_le_norm_mul_norm (x y : X) : |pairing2 x y| ≤ norm2 x * norm2 y := by
  have h1 := abs_le.mp (abs_dist_sub_le x y 0)
  unfold pairing2 norm2
  rw [abs_le]
  constructor <;> nlinarith [dist_nonneg (x := x) (y := y), dist_triangle_right x y 0]
theorem continuous_inner2 : Continuous fun p : X × X => pairing2 p.1 p.2 := by
  unfold pairing2 norm2
  fun_prop
theorem continuous_smul2 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := MetricCone2.continuous_smul2
theorem inner_isometry_of_map_zero {Y : Type*} [MetricSpace Y] [MetricCone Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0)
    (x y : X) : pairing2 (f x) (f y) = pairing2 x y := by
  unfold pairing2 norm2
  rw [← h0, hf.dist_eq, hf.dist_eq, hf.dist_eq]
end Metric
theorem inner_smul_smul (a b : ℝ≥0) (x y : X) : pairing2 (a • x) (b • y) = a * b * pairing2 x y :=
  MetricCone2.inner_smul_smul a b x y
theorem inner_box_left_of_compatible (z x y : X) : pairing2 z x + pairing2 z y ≤ pairing2 z (x ⊞₂ y) := MetricCone2.inner_box_left_of_compatible z x y
theorem normOf_box_sq (x y : X) : norm2 (x ⊞₂ y) ^ 2 = norm2 x ^ 2 + norm2 y ^ 2 + 2 * pairing2 x y :=
  MetricCone2.normOf_box_sq x y
theorem dist_box_eq_of_compatible (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' :=
  MetricCone2.dist_box_eq_of_compatible x y x' y'
theorem dist_self_box (x y : X) : dist x (x ⊞₂ y) = norm2 y := MetricCone2.dist_self_box x y
theorem inner_four_point_le (x x' y y' : X) : pairing2 x y - pairing2 x' y - pairing2 x y' + pairing2 x' y' ≤ dist x x' * dist y y' :=
  MetricCone2.inner_four_point_le x x' y y'
theorem FlatSubcone.box_assoc2 {K : Set X} (h : FlatSubcone K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := MetricCone2.box_assoc_of_flat_subcone h hx hy hz
theorem box_comm (x y : X) : x ⊞₂ y = y ⊞₂ x := MetricCone2.box_comm x y
@[simp] theorem box_zero (x : X) : x ⊞₂ 0 = x := MetricCone2.box_zero x
@[simp] theorem zero_box (x : X) : 0 ⊞₂ x = x := by rw [box_comm, box_zero]
theorem smul_box (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := MetricCone2.smul_box a x y
theorem smul_box_smul_same (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x :=
  MetricCone2.smul_box_smul_same a b x
theorem smul_geodesic (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • CompleteCATZeroSpace.interp x y t = CompleteCATZeroSpace.interp (a • x) (a • y) t := MetricCone2.smul_geodesic a x y ht
theorem geodesic_eq_smul_box (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    CompleteCATZeroSpace.interp x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := MetricCone2.geodesic_eq_smul_box x y ht
theorem mid_eq_half_smul_box (x y : X) : CompleteCATZeroSpace.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  show _ = (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • _)
  norm_num [smul_smul]
theorem inner_sub_le_norm_mul_dist (x y y' : X) : pairing2 x y - pairing2 x y' ≤ norm2 x * dist y y' := by
  simpa [norm2] using inner_four_point_le x 0 y y'
theorem abs_inner_sub_le_norm_mul_dist (x y y' : X) : |pairing2 x y - pairing2 x y'| ≤ norm2 x * dist y y' :=
  abs_sub_le_iff.mpr ⟨inner_sub_le_norm_mul_dist x y y', dist_comm y y' ▸ inner_sub_le_norm_mul_dist x y' y⟩
theorem inner_smul_left2 (a : ℝ≥0) (x y : X) : pairing2 (a • x) y = a * pairing2 x y :=
  MetricCone2.inner_smul_left2 a x y
theorem inner_smul_right2 (a : ℝ≥0) (x y : X) : pairing2 x (a • y) = a * pairing2 x y :=
  MetricCone2.inner_smul_right2 a x y
theorem geodesic_concave_inner (z : X) : CompleteCATZeroSpace.isGeodesicConcave (pairing2 z) := MetricCone2.geodesic_concave_inner z
theorem continuous_box : Continuous fun p : X × X => p.1 ⊞₂ p.2 := MetricCone2.continuous_box
theorem eq_add_of_norm_le {w x y : X} (h : norm2 w ≤ norm2 (x ⊞₂ y)) (h' : norm2 (x ⊞₂ y) ^ 2 ≤ pairing2 w x + pairing2 w y) :
    w = x ⊞₂ y := MetricCone2.eq_add_of_norm_le h h'

theorem map_box_of_dist_eq {Y : Type*} [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] {f : X → Y}
    (hf : LipschitzWith 1 f)
    (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
    f (x ⊞₂ y) = f x ⊞₂ f y := by
  have hx := CompleteCATZeroSpace.dist_mid_sq_le x y x
  have hy := CompleteCATZeroSpace.dist_mid_sq_le x y y
  have hp := CompleteCATZeroSpace.dist_mid_sq_le (f x) (f y) (f (CompleteCATZeroSpace.mid x y))
  have l1 := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (CompleteCATZeroSpace.mid x y) x) 2
  have hMidDistSqLe := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (CompleteCATZeroSpace.mid x y) y) 2
  simp [h, dist_comm (CompleteCATZeroSpace.mid x y), dist_comm y x] at l1 hMidDistSqLe hx hy hp
  have hm : f (CompleteCATZeroSpace.mid x y) = CompleteCATZeroSpace.mid (f x) (f y) := dist_le_zero.mp (by nlinarith)
  show f ((2 : ℝ≥0) • _) = (2 : ℝ≥0) • _
  rw [hs, hm]
theorem convex_of_smul_box_mem {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) : CompleteCATZeroSpace.isGeodesicConvex K := fun x hx y hy t ht => by
  rw [geodesic_eq_smul_box x y ht]
  exact hb _ (hs _ _ hx) _ (hs _ _ hy)
theorem box_mem_of_convex_smul {K : Set X} (h : CompleteCATZeroSpace.isGeodesicConvex K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K :=
  hs 2 _ (h x hx y hy _ MetricCone2.half_mem_Icc)
theorem inner_proj_cone {K : Set X} (h : CompleteCATZeroSpace.ClosedConvexSet K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    pairing2 z (CompleteCATZeroSpace.proj K z) = norm2 (CompleteCATZeroSpace.proj K z) ^ 2 ∧
      ∀ u ∈ K, pairing2 z u ≤ pairing2 (CompleteCATZeroSpace.proj K z) u :=
  MetricCone2.inner_proj_cone h hs z
theorem inner_barycenter_bounds [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    (∀ u, ∑ i ∈ s, w i * pairing2 (x i) u ≤ pairing2 (CompleteCATZeroSpace.weightedBarycenter s w x) u) ∧
      ∑ i ∈ s, w i * pairing2 (x i) (CompleteCATZeroSpace.weightedBarycenter s w x) = norm2 (CompleteCATZeroSpace.weightedBarycenter s w x) ^ 2 :=
  MetricCone2.inner_barycenter_bounds s w x h0 h1
theorem inductiveMean_eq_inv_smul_sum (x : ℕ → X) (n : ℕ) :
    CompleteCATZeroSpace.runningMean x n = ((n : ℝ≥0) + 1)⁻¹ • boxSum x (n + 1) :=
  MetricCone2.inductiveMean_eq_inv_smul_sum x n
theorem sum_inner_le_inner_sum (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, pairing2 z (x i) ≤ pairing2 z (boxSum x n) :=
  MetricCone2.sum_inner_le_inner_sum z x n
theorem antitone_dist_box_smul (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  MetricCone2.antitone_dist_box_smul V x y
theorem smul_ray_constant_speed (x : X) : CompleteCATZeroSpace.isConstSpeedGeodesic (fun t : ℝ≥0 => t • x) (norm2 x) := fun s t =>
  (MetricCone.dist_scale s t x).trans (mul_comm _ _)
theorem ray_functional_eq_inner (x n : X) : CompleteCATZeroSpace.busemannSlope (fun t : ℝ≥0 => t • x) n = pairing2 x n :=
  MetricCone2.ray_functional_eq_inner x n
end MetricCone

end AuxiliaryTheory
