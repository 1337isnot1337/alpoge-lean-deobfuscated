/- Reading edition
Studies adding scaled rotated index elements that fix a restricted family, proving
isometry, midpoint compatibility, near fixed stability and a gram decrease estimate, plus
a signed digit decomposition.
-/

module
public import P.AuxiliaryBounds.N.NearFixedVectorsAndPartitionCancellation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {I₀ : Finset CoordSlot} {g : RenamingGroup}

private theorem fixedSet_closed_convex : ClosedConvexSet {y : W.M.F | Invariant2 (restrictTo I₀) y} :=
  IsBoxCone.closed_convex_nonempty (stabilizer_fixed_closed_subcone (X := W.M.F) (restrictTo I₀)).1 (stabilizer_fixed_closed_subcone (X := W.M.F) (restrictTo I₀)).2

private theorem rotated_index_add_partition_eq_zero (hg : rename2 g (restrictTo I₀) = restrictTo I₀) (θ : ℝ≥0) :
    θ • (g • indexElement W I₀) ⊞₂ θ • partitionValue W (restrictTo I₀) = 0 := by
  have h : partitionValue W (restrictTo I₀) ⊞₂ g • indexElement W I₀ = 0 := partition_opposite_smul_indexElement hg
  rw [← smul_box, box_comm, h, MetricCone.smul_zero2]

private theorem rotated_index_relation (hg : rename2 g (restrictTo I₀) = restrictTo I₀) {u : W.M.F} (hu : Invariant2 (restrictTo I₀) u) (θ : ℝ≥0) :
    Orthogonal2 (θ • (g • indexElement W I₀)) (θ • partitionValue W (restrictTo I₀)) u := by
  have h : pairing2 u (partitionValue W (restrictTo I₀)) + pairing2 u (g • indexElement W I₀) = 0 := partition_index_compatible hg hu
  show pairing2 u (θ • (g • indexElement W I₀)) + pairing2 u (θ • partitionValue W (restrictTo I₀)) = 0
  rw [inner_smul_right2, inner_smul_right2]
  calc (θ : ℝ) * pairing2 u (g • indexElement W I₀) + θ * pairing2 u (partitionValue W (restrictTo I₀))
      = θ * (pairing2 u (partitionValue W (restrictTo I₀)) + pairing2 u (g • indexElement W I₀)) := by ring
    _ = 0 := by rw [h, mul_zero]

theorem nearFixed.of_dist_le3 {η r : ℝ} {u u' : W.M.F} (hu : nearFixed I₀ η u) (h : dist u u' ≤ r) : nearFixed I₀ (η + r) u' := by
  unfold nearFixed at hu ⊢
  calc dist u' (stabilizerProj (restrictTo I₀) u') ≤ dist u' (stabilizerProj (restrictTo I₀) u) := dist_proj_le fixedSet_closed_convex u' (proj_mem fixedSet_closed_convex u)
    _ ≤ dist u' u + dist u (stabilizerProj (restrictTo I₀) u) := dist_triangle _ _ _
    _ ≤ η + r := by rw [dist_comm] at h; linarith

theorem nearFixed.dist_smul_le_two_mul_of_stabilizes {η : ℝ} {u : W.M.F} (hu : nearFixed I₀ η u) (hg : rename2 g (restrictTo I₀) = restrictTo I₀) :
    dist (g • u) u ≤ 2 * η := by
  have hp : Invariant2 (restrictTo I₀) (stabilizerProj (restrictTo I₀) u) := proj_mem fixedSet_closed_convex u
  have hgp : g • stabilizerProj (restrictTo I₀) u = stabilizerProj (restrictTo I₀) u := hp g hg
  unfold nearFixed at hu
  calc dist (g • u) u ≤ dist (g • u) (g • stabilizerProj (restrictTo I₀) u) + dist (g • stabilizerProj (restrictTo I₀) u) u := dist_triangle _ _ _
    _ = dist u (stabilizerProj (restrictTo I₀) u) + dist (stabilizerProj (restrictTo I₀) u) u := by rw [_root_.dist_smul, hgp]
    _ ≤ 2 * η := by rw [dist_comm (stabilizerProj (restrictTo I₀) u) u]; linarith

theorem dist_add_rotated_index (hg : rename2 g (restrictTo I₀) = restrictTo I₀) {u u' : W.M.F} (hu : Invariant2 (restrictTo I₀) u)
    (hu' : Invariant2 (restrictTo I₀) u') (θ : ℝ≥0) :
    dist (u ⊞₂ θ • (g • indexElement W I₀)) (u' ⊞₂ θ • (g • indexElement W I₀)) = dist u u' := by
  exact Orthogonal2.dist_box_eq_of_compatible (rotated_index_add_partition_eq_zero hg θ) (rotated_index_relation hg hu θ) (rotated_index_relation hg hu' θ)

theorem mid_add_rotated_index (hg : rename2 g (restrictTo I₀) = restrictTo I₀) {u u' : W.M.F} (hu : Invariant2 (restrictTo I₀) u)
    (hu' : Invariant2 (restrictTo I₀) u') (θ : ℝ≥0) :
    mid u u' ⊞₂ θ • (g • indexElement W I₀) = mid (u ⊞₂ θ • (g • indexElement W I₀)) (u' ⊞₂ θ • (g • indexElement W I₀)) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm : Invariant2 (restrictTo I₀) (interp u u' (1 / 2)) := fixedSet_closed_convex.convex u hu u' hu' _ ht
  unfold CompleteCATZeroSpace.mid
  apply eq_geodesic_of_dist_le ht
  · rw [dist_add_rotated_index hg hu hm, dist_add_rotated_index hg hu hu', dist_left_geodesic u u' ht]
  · rw [dist_add_rotated_index hg hm hu', dist_add_rotated_index hg hu hu', dist_geodesic_right u u' ht]

theorem gram_add_rotated_index_le (hg : rename2 g (restrictTo I₀) = restrictTo I₀) {η : ℝ} {z y : W.M.F} (hz : nearFixed I₀ η z)
    (θ : ℝ≥0) :
    pairing2 (z ⊞₂ θ • (g • indexElement W I₀)) y ≤ pairing2 z y - θ * pairing2 (partitionValue W (restrictTo I₀)) y + 2 * η * norm2 y := by
  have hStabilizerProj : Invariant2 (restrictTo I₀) (stabilizerProj (restrictTo I₀) z) := proj_mem fixedSet_closed_convex z
  have hDistProjLeEta : dist z (stabilizerProj (restrictTo I₀) z) ≤ η := hz
  have h1 := inner_sub_le_norm_mul_dist y (z ⊞₂ θ • (g • indexElement W I₀)) (stabilizerProj (restrictTo I₀) z ⊞₂ θ • (g • indexElement W I₀))
  have h2 : dist (z ⊞₂ θ • (g • indexElement W I₀)) (stabilizerProj (restrictTo I₀) z ⊞₂ θ • (g • indexElement W I₀)) ≤ η := by
    have := dist_box_eq_of_compatible z (θ • (g • indexElement W I₀)) (stabilizerProj (restrictTo I₀) z) (θ • (g • indexElement W I₀))
    rw [dist_self, add_zero] at this
    linarith
  have h3 := inner_box_left_of_compatible y (stabilizerProj (restrictTo I₀) z ⊞₂ θ • (g • indexElement W I₀)) (θ • partitionValue W (restrictTo I₀))
  rw [Orthogonal2.field_point_ext_of_base_change (rotated_index_add_partition_eq_zero hg θ) (rotated_index_relation hg hStabilizerProj θ), inner_smul_right2] at h3
  have h4 := inner_sub_le_norm_mul_dist y (stabilizerProj (restrictTo I₀) z) z
  rw [dist_comm] at h4
  have hy0 := normOf_nonneg y
  have h5 := mul_le_mul_of_nonneg_left h2 hy0
  have hScaledInequality := mul_le_mul_of_nonneg_left hDistProjLeEta hy0
  rw [inner_comm (z ⊞₂ θ • (g • indexElement W I₀)) y, inner_comm z y, inner_comm (partitionValue W (restrictTo I₀)) y]
  linarith

theorem exists_signed_digit_decomposition {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) :
    ∃ (B : SignedDigitExpansion) (u : W.M.F), B.refinesBlock Z ∧ FixedByFiniteCoordStabilizer u ∧ g • indexElement W I₀ = u ⊞₂ B.neg2 W := by
  obtain ⟨I, hI⟩ := hDataZ.rename2 g⁻¹
  have hd : Disjoint I₀ (I \ I₀) := Finset.disjoint_sdiff
  have hU : I₀ ∪ (I \ I₀) = I₀ ∪ I := Finset.union_sdiff_self_eq_union
  have hF : determinedBy (rename2 g⁻¹ Z) (restrictTo (I₀ ∪ (I \ I₀))) := fun ω ω' h =>
    hI (fun i hi => congrFun h ⟨i, by rw [hU]; exact Finset.mem_union_right _ hi⟩)
  have hIs : (SignedDigitExpansion.copySupport (I₀ ∪ (I \ I₀))).Is (restrictTo (I₀ ∪ (I \ I₀))) := Locality.copySupport_is_iff_ker_eq_agreeOn.2 rfl
  have hB : (SignedDigitExpansion.copySupport (I₀ ∪ (I \ I₀))).refinesBlock (rename2 g⁻¹ Z) := by
    show (SignedDigitExpansion.copySupport (I₀ ∪ (I \ I₀))).coord3 ≤ Setoid.ker (rename2 g⁻¹ Z)
    rw [← hIs]
    intro a b hab
    exact hF a b hab
  have hB' := Locality.depends_on_block_move hB g
  rw [Locality.rename_rename_inv] at hB'
  obtain ⟨I', hI'⟩ := (Locality.loc_restrict (I \ I₀)).rename2 g
  refine ⟨(SignedDigitExpansion.copySupport (I₀ ∪ (I \ I₀))).move g, g • partitionValue W (restrictTo (I \ I₀)), hB', ⟨I', ?_⟩, ?_⟩
  · exact ((partitionElement_fixedByStabilizer (Locality.loc_restrict (I \ I₀))).smul g).mono
      (fun ω ω' h => hI' (fun i hi => congrFun h ⟨i, hi⟩))
  · rw [indexElement_eq_box_union hd, smul_box2]
    simp only [SignedDigitExpansion.neg2, SignedDigitExpansion.move, SignedDigitExpansion.copySupport, mul_one]

end ZeroEstimates
