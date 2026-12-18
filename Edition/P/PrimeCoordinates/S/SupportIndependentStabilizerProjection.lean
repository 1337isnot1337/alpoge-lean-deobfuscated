/- Reading edition
For dense EquivariantModel W, stabilizerProj (restrictTo I) (u ⊞₂ θ • indexElement W
I) is support-independent and obeys a disjoint box-error bound under InFixedPolar.
-/

module

public import P.PrimeCoordinates.A.ApproximateShiftOrderAndStabilizerProjection
import P.PrimeCoordinates.S.StabilizerAndSupportProjections

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.SupportedStabilizerProjections
open MetricCone CompleteCATZeroSpace

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' m m' u x y : X}

theorem gram_box_smul_opposite (h : n ⊞₂ n' = 0) (hu : PairingSumZero n n' u) (hx : PairingSumZero n n' x) (θ : ℝ≥0) :
    pairing2 (u ⊞₂ θ • n') x = pairing2 u x - θ * pairing2 n x := by
  have e : pairing2 x n + pairing2 x n' = 0 := hx
  rw [inner_comm, PairingSumZero.inner_box_right_of_pairingSumZero (smul_box_eq_zero ((box_comm n' n).trans h) θ) (hu.symm.smul_left2 θ) (hx.symm.smul_left2 θ),
    inner_smul_right2, inner_comm u, inner_comm n, eq_neg_of_add_eq_zero_right e]
  ring

theorem box_interchange_of_orthogonal (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : PairingSumZero n n' x) (hy : PairingSumZero n n' y) (hx' : PairingSumZero m m' x)
    (hy' : PairingSumZero m m' y) (hn : PairingSumZero m m' n) : (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  rw [← PairingSumZero.box_assoc2 h' (hx'.box h' hy') hn, ← PairingSumZero.box_assoc2 h' (hx'.box h' hn) hy', box_comm x y, PairingSumZero.box_assoc2 h hy hx,
    box_comm y]
end Cone

variable {I J : Finset CoordSlot}

theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) := dependsOn_iff_kerOn.2 le_rfl
theorem restrict_determinedBy_of_subset (h : I ⊆ J) : determinedBy (restrictTo I) (restrictTo J) := fun _ _ e =>
  funext fun n => congrFun e ⟨n, h n.2⟩
theorem restrict_union_determinedBy_pair (I J : Finset CoordSlot) : determinedBy (restrictTo (I ∪ J)) (pair2 (restrictTo I) (restrictTo J)) := fun _ _ e =>
  (agreeOn_union I J).ge (show (agreeOn I ⊓ agreeOn J) _ _ from Prod.ext_iff.1 e)
theorem pair_determinedBy_restrict_union (I J : Finset CoordSlot) : determinedBy (pair2 (restrictTo I) (restrictTo J)) (restrictTo (I ∪ J)) := fun _ _ e =>
  Prod.ext (restrict_determinedBy_of_subset Finset.subset_union_left _ _ e) (restrict_determinedBy_of_subset Finset.subset_union_right _ _ e)
theorem determinedBy_restrict_of_dependsOn {Γ : Type} {Z : SampleDomain → Γ} (h : DependsOn Z (I : Set CoordSlot)) : determinedBy Z (restrictTo I) :=
  fun _ _ e => dependsOn_iff_kerOn.1 h e

variable {K : Type} [Field K] {W : EquivariantModel K}

theorem supported_index_element (I : Finset CoordSlot) : SupportedOn I (indexElement W I) := supported_of_adapted_path (PartitionPath.supported_negative_step le_top)
theorem in_fixed_polar_of_finset (I : Finset CoordSlot) : InFixedPolar (indexElement W I) := polar_of_adapted_path ⟨I, PartitionPath.supported_negative_step le_top⟩
theorem smul_indexElement_of_renaming {g : RenamingGroup} (hg : Renaming g.1 I) : g • indexElement W I = indexElement W I :=
  (CoordBlock.neg_eq_of_agreeOff_eq (B := ⟨g, I⟩) (B' := CoordBlock.ofFinset I) hg.move_coordinate_relations.2).trans (one_smul _ _)

variable [W.IsDense] {u x : W.M.F}

theorem orthogonal_index_of_supported (h : SupportedOn I x) : PairingSumZero (partitionValue W (restrictTo I)) (indexElement W I) x := (partition_index_opposite I).cancelsOnSteps_iff_innerCancels.1 h.cancelsOnSteps
theorem orthogonal_index_of_disjoint_support (h : SupportedOn J x) (hd : Disjoint I J) : PairingSumZero (partitionValue W (restrictTo I)) (indexElement W I) x :=
  (partition_index_opposite I).cancelsOnSteps_iff_innerCancels.1 fun t => cellSplit_of_disjointGenerated (h.stepsDisjointGenerated hd t)

private theorem gram_union_shift_le_of_fixed (hd : Disjoint I J) (hu : SupportedOn I u) (hx : Invariant2 (restrictTo (I ∪ J)) x) (θ : ℝ≥0) :
    pairing2 (u ⊞₂ θ • indexElement W (I ∪ J)) x ≤ pairing2 (u ⊞₂ θ • indexElement W I) x := by
  have hOrth := orthogonal_index_of_supported (hx.supported_on_of_depends_on (restrict_dependsOn _))
  have level : pairing2 x (partitionValue W (restrictTo (I ∪ J))) + pairing2 x (indexElement W (I ∪ J)) = 0 := hOrth
  have split := inner_add_le_inner_box x (partitionValue W (restrictTo J)) (indexElement W (I ∪ J))
  have pos := gram_nonneg_of_le_self partition_equivariant_polar partition_element_le_self (coordinate_restriction_uniform J) (show FixedByFiniteCoordStabilizer x from ⟨_, hx⟩)
  have low := inner_add_le_inner_box x u (θ • indexElement W I)
  rw [← indexElement_eq_box_union hd, inner_comm x (partitionValue W (restrictTo J))] at split
  rw [inner_smul_right2, inner_comm x (_ ⊞₂ _), inner_comm x u] at low
  rw [gram_box_smul_opposite (partition_index_opposite _) (orthogonal_index_of_supported (hu.mono Finset.subset_union_left)) hOrth, inner_comm (partitionValue W _) x]
  nlinarith [θ.coe_nonneg]

private theorem gram_shift_le_union_of_supported (hd : Disjoint I J) (hu : SupportedOn I u) (hx : SupportedOn I x) (θ : ℝ≥0) :
    pairing2 (u ⊞₂ θ • indexElement W I) x ≤ pairing2 (u ⊞₂ θ • indexElement W (I ∪ J)) x := by
  have hOrth := orthogonal_index_of_supported hx
  have level : pairing2 x (partitionValue W (restrictTo I)) + pairing2 x (indexElement W I) = 0 := hOrth
  have split := inner_add_le_inner_box x (indexElement W I) (indexElement W J)
  have low := inner_add_le_inner_box x u (θ • indexElement W (I ∪ J))
  rw [← indexElement_disjoint_union hd, inner_comm x (indexElement W J), gram_eq_zero_of_disjoint_support hd.symm (in_fixed_polar_of_finset J) (supported_index_element J) hx] at split
  rw [inner_smul_right2, inner_comm x (_ ⊞₂ _), inner_comm x u] at low
  rw [gram_box_smul_opposite (partition_index_opposite _) (orthogonal_index_of_supported hu) hOrth, inner_comm (partitionValue W _) x]
  nlinarith [θ.coe_nonneg]

theorem stabilizerProj_shift_disjoint_union (hd : Disjoint I J) (hu : SupportedOn I u) (θ : ℝ≥0) :
    stabilizerProj (restrictTo (I ∪ J)) (u ⊞₂ θ • indexElement W (I ∪ J)) = stabilizerProj (restrictTo I) (u ⊞₂ θ • indexElement W I) := by
  obtain ⟨cone, closed⟩ := stabilizer_fixed_closed_subcone (X := W.M.F) (restrictTo (I ∪ J))
  obtain ⟨hFixedCone, hFixedClosed⟩ := stabilizer_fixed_closed_subcone (X := W.M.F) (restrictTo I)
  obtain ⟨mem, sq, -, -, hConeEstimate⟩ := subcone_projection_estimates cone closed (u ⊞₂ θ • indexElement W (I ∪ J))
  obtain ⟨mem₁, sq₁, le₁, -⟩ := subcone_projection_estimates hFixedCone hFixedClosed (u ⊞₂ θ • indexElement W I)
  rw [stabilizerProj, stabilizerProj]
  set p := proj {y : W.M.F | Invariant2 (restrictTo (I ∪ J)) y} (u ⊞₂ θ • indexElement W (I ∪ J))
  set p₁ := proj {y : W.M.F | Invariant2 (restrictTo I) y} (u ⊞₂ θ • indexElement W I)
  have hRestrictEq : supportProj I p = stabilizerProj (restrictTo I) p :=
    support_proj_eq_stabilizer_proj hd (restrict_dependsOn I) (restrict_dependsOn J) (Invariant2.mono mem (restrict_union_determinedBy_pair I J))
  have avg : pairing2 p (u ⊞₂ θ • indexElement W I) ≤ pairing2 (supportProj I p) (u ⊞₂ θ • indexElement W I) :=
    (subcone_projection_estimates (supported_on_closed_subcone I).1 (supported_on_closed_subcone I).2 p).2.2.1 _
      ((supported_on_closed_subcone I).1.box _ hu _ ((supported_on_closed_subcone I).1.smul θ _ (supported_index_element I)))
  have down := gram_union_shift_le_of_fixed hd hu mem θ
  have top := le₁ _ (subcone_projection_estimates hFixedCone hFixedClosed p).1
  have cs := (le_abs_self _).trans (abs_inner_le_norm_mul_norm p₁ (stabilizerProj (restrictTo I) p))
  have short : norm2 (stabilizerProj (restrictTo I) p) ≤ norm2 p := by
    have := EquivariantIndependence.norm_sq_eq_proj_sq_add_dist_sq hFixedCone hFixedClosed p
    exact le_of_sq_le_sq (by rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)) (normOf_nonneg _)
  rw [hRestrictEq, inner_comm p, inner_comm (stabilizerProj _ _)] at avg
  have norm : norm2 p ^ 2 ≤ norm2 p₁ * norm2 p :=
    sq.symm.trans_le (down.trans (avg.trans (top.trans
      (cs.trans (mul_le_mul_of_nonneg_left short (normOf_nonneg _))))))
  have up := gram_shift_le_union_of_supported hd hu (Invariant2.supported_on_of_depends_on mem₁ (restrict_dependsOn I)) θ
  have close := hConeEstimate p₁ (Invariant2.mono mem₁ (restrict_determinedBy_of_subset Finset.subset_union_left))
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (norm2 p - norm2 p₁)]

theorem stabilizerProj_shift_of_subset (h : I ⊆ J) (hu : SupportedOn I u) (θ : ℝ≥0) :
    stabilizerProj (restrictTo J) (u ⊞₂ θ • indexElement W J) = stabilizerProj (restrictTo I) (u ⊞₂ θ • indexElement W I) := by
  rw [← stabilizerProj_shift_disjoint_union (J := J \ I) Finset.disjoint_sdiff hu θ, Finset.union_sdiff_of_subset h]

theorem stabilizerProj_shift_support_indep (hI : SupportedOn I u) (hIndexJ : SupportedOn J u) (θ : ℝ≥0) :
    stabilizerProj (restrictTo I) (u ⊞₂ θ • indexElement W I) = stabilizerProj (restrictTo J) (u ⊞₂ θ • indexElement W J) :=
  (stabilizerProj_shift_of_subset Finset.subset_union_left hI θ).symm.trans (stabilizerProj_shift_of_subset Finset.subset_union_right hIndexJ θ)

theorem box_index_shift_disjoint_union (hd : Disjoint I J) {u₁ u2 : W.M.F} (h₁ : SupportedOn I u₁) (h₂ : SupportedOn J u2) (θ : ℝ≥0) :
    (u₁ ⊞₂ u2) ⊞₂ θ • indexElement W (I ∪ J) = (u₁ ⊞₂ θ • indexElement W I) ⊞₂ (u2 ⊞₂ θ • indexElement W J) := by
  rw [indexElement_disjoint_union hd, smul_box]
  exact box_interchange_of_orthogonal (smul_box_eq_zero (partition_index_opposite I).symm θ) (smul_box_eq_zero (partition_index_opposite J).symm θ)
    ((orthogonal_index_of_supported h₁).symm.smul_left2 θ) ((orthogonal_index_of_disjoint_support h₂ hd).symm.smul_left2 θ) ((orthogonal_index_of_disjoint_support h₁ hd.symm).symm.smul_left2 θ)
    ((orthogonal_index_of_supported h₂).symm.smul_left2 θ) (((orthogonal_index_of_disjoint_support (supported_index_element I) hd.symm).symm.smul θ).smul_left2 θ)

theorem dist_sq_stabilizerProj_box_le (hd : Disjoint I J) {u₁ u2 : W.M.F} (h₁ : SupportedOn I u₁) (h₂ : SupportedOn J u2) (θ : ℝ≥0)
    (n₁ : InFixedPolar u₁) (n₁' : InFixedPolar (stabilizerProj (restrictTo I) (u₁ ⊞₂ θ • indexElement W I))) :
    dist (stabilizerProj (restrictTo (I ∪ J)) ((u₁ ⊞₂ u2) ⊞₂ θ • indexElement W (I ∪ J)))
        (stabilizerProj (restrictTo I) (u₁ ⊞₂ θ • indexElement W I) ⊞₂ stabilizerProj (restrictTo J) (u2 ⊞₂ θ • indexElement W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • indexElement W I) (stabilizerProj (restrictTo I) (u₁ ⊞₂ θ • indexElement W I)) *
        norm2 (fixedProj (stabilizerProj (restrictTo J) (u2 ⊞₂ θ • indexElement W J))) := by
  have on : ∀ {I : Finset CoordSlot} {u : W.M.F}, SupportedOn I u → SupportedOn I (u ⊞₂ θ • indexElement W I) := fun {I _} hu =>
    (supported_on_closed_subcone I).1.box _ hu _ ((supported_on_closed_subcone I).1.smul θ _ (supported_index_element I))
  have loc := (coordinate_restriction_uniform I).1
  rw [box_index_shift_disjoint_union hd h₁ h₂, stabilizer_proj_eq_of_mutual_dep (restrict_union_determinedBy_pair I J) (pair_determinedBy_restrict_union I J)]
  exact dist_pair_proj_sq_le_of_disjoint hd (restrict_dependsOn I) (restrict_dependsOn J) (on h₁) (on h₂)
    (polar_box_smul_opposites (partition_index_opposite I) ⟨polar_partitionElement loc, (partitionElement_fixedByStabilizer loc).finitely_supported loc⟩ ⟨in_fixed_polar_of_finset I, I, supported_index_element I⟩ n₁ h₁.cancelsOnSteps θ).2 n₁'

end AuxiliaryTheory.PrimeCoordinates.SupportedStabilizerProjections
