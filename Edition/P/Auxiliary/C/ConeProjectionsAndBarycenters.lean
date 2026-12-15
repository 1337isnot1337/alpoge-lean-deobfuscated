/- Reading edition
Proves gram inequalities for metric projections onto closed convex cones, expands weighted
squared distances, characterizes weighted barycenters by gram bounds, and computes a
directional limit along a scaled ray as a gram pairing.
-/

module

public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.Auxiliary.C.CATZeroRunningMeanEstimates

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.MetricCone.MetricCone2
open CompleteCATZeroSpace

variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem inner_proj_cone {K : Set X} (h : ClosedConvexSet K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    pairing2 z (proj K z) = norm2 (proj K z) ^ 2 ∧ ∀ u ∈ K, pairing2 z u ≤ pairing2 (proj K z) u := by
  obtain ⟨hp, hWitness⟩ := proj_mem_and_pythagorean h z
  set p := proj K z
  have h0 : (0 : X) ∈ K := by simpa [MetricCone.zero_smul'] using hs 0 p hp
  have a0 := hWitness 0 h0
  have a2 := hWitness _ (hs 2 p hp)
  rw [dist_sq_eq_norm_sq_sub_inner z p, dist_sq_eq_norm_sq_sub_inner p 0, dist_sq_eq_norm_sq_sub_inner z 0] at a0
  simp only [normOf_zero, inner_zero_right2] at a0
  rw [dist_sq_eq_norm_sq_sub_inner z p, dist_sq_eq_norm_sq_sub_inner p, dist_sq_eq_norm_sq_sub_inner z, normOf_smul, inner_smul_right2, inner_smul_right2,
    inner_self] at a2
  push_cast at a2
  have e : pairing2 z p = norm2 p ^ 2 := by nlinarith
  refine ⟨e, fun u hu => ?_⟩
  have a := hWitness u hu
  rw [dist_sq_eq_norm_sq_sub_inner z p, dist_sq_eq_norm_sq_sub_inner p u, dist_sq_eq_norm_sq_sub_inner z u, e] at a
  linarith

omit [CompleteCATZeroSpace X] in
theorem weighted_dist_sq_expansion {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1)
    (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      norm2 u ^ 2 + ∑ i ∈ s, w i * norm2 (x i) ^ 2 - 2 * ∑ i ∈ s, w i * pairing2 (x i) u := by
  have e : ∀ i ∈ s, w i * dist u (x i) ^ 2 =
      w i * norm2 u ^ 2 + w i * norm2 (x i) ^ 2 - 2 * (w i * pairing2 (x i) u) := fun i _ => by
    rw [dist_sq_eq_norm_sq_sub_inner, inner_comm]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, h1, one_mul]

theorem inner_barycenter_bounds [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * pairing2 (x i) u ≤ pairing2 (weightedBarycenter s w x) u) ∧
      ∑ i ∈ s, w i * pairing2 (x i) (weightedBarycenter s w x) = norm2 (weightedBarycenter s w x) ^ 2 := by
  set b := weightedBarycenter s w x
  have hWitness := fun z => barycenter_variance_le s w x h0 h1 z
  simp only [weighted_dist_sq_expansion s w x h1] at hWitness
  have a0 := hWitness 0
  have a2 := hWitness ((2 : ℝ≥0) • b)
  simp only [inner_zero_right2, mul_zero, Finset.sum_const_zero, normOf_zero] at a0
  have e2 : ∑ i ∈ s, w i * pairing2 (x i) ((2 : ℝ≥0) • b) = 2 * ∑ i ∈ s, w i * pairing2 (x i) b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right2]; push_cast; ring
  rw [e2, dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_left2, inner_self] at a2
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_zero, gram_zero_left4] at a0
  push_cast at a2
  have e : ∑ i ∈ s, w i * pairing2 (x i) b = norm2 b ^ 2 := by nlinarith
  refine ⟨fun u => ?_, e⟩
  have a := hWitness u
  rw [e, dist_sq_eq_norm_sq_sub_inner, inner_comm u b] at a
  linarith

theorem ray_functional_eq_inner (x n : X) : busemannSlope (fun t : ℝ≥0 => t • x) n = pairing2 x n := by
  refine Tendsto.limUnder_eq ?_
  have hc : Tendsto (fun t : ℝ≥0 => pairing2 x n - norm2 n ^ 2 / (2 * t)) atTop (𝓝 (pairing2 x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop two_pos))
  rw [sub_zero] at hc
  refine hc.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [MetricCone.zero_smul']
  rw [dist_sq_eq_norm_sq_sub_inner n, dist_comm, ← norm2, normOf_smul, inner_smul_right2, inner_comm n x]
  field_simp
  ring

end AuxiliaryTheory.MetricCone.MetricCone2
