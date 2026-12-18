/- Reading edition
Studies partition elements indexed by finite sets of pair indices, their locality through
restrictions, support and fixed polar properties, and how stabilizer projections of box
sums with these elements combine across disjoint index sets.
-/

module

public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder

import P.PrimeCoordinates.F.FixedPointProjectionStabilizer

@[expose] public section

open scoped NNReal

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.SupportedStabilizerProjections

open MetricCone CompleteCATZeroSpace

section Cone

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' m m' u x y : X}

theorem gram_box_smul_opposite (h : n ⊞₂ n' = 0) (hu : Orthogonal2 n n' u) (hx : Orthogonal2 n n' x) (θ : ℝ≥0) :
    pairing2 (u ⊞₂ θ • n') x = pairing2 u x - θ * pairing2 n x := by
  have hx' : pairing2 x n + pairing2 x n' = 0 := hx
  have h2 : box (θ • n') (θ • n) = 0 := by rw [box_comm]; exact smul_box_eq_zero h θ
  rw [inner_comm, Orthogonal2.inner_box_left_of_compatible h2 (hu.symm.smul_left2 θ) (hx.symm.smul_left2 θ), inner_smul_right2,
    inner_comm x u, inner_comm n x]
  linear_combination (θ : ℝ) * hx'

theorem box_interchange_of_orthogonal (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : Orthogonal2 n n' x) (hy : Orthogonal2 n n' y)
    (hx' : Orthogonal2 m m' x) (hy' : Orthogonal2 m m' y) (hn : Orthogonal2 m m' n) :
    (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  have e : box (box x y) n = box (box x n) y := by rw [box_comm x y, Orthogonal2.box_assoc2 h hy hx, box_comm]
  rw [← Orthogonal2.box_assoc2 h' (Orthogonal2.box h' hx' hy') hn, e, Orthogonal2.box_assoc2 h' (Orthogonal2.box h' hx' hn) hy']

end Cone

variable {I J : Finset CoordSlot}

theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) :=
  Locality.restrict_dependsOn I

theorem pair_index_mutual_dependence (h : I ⊆ J) : determinedBy (restrictTo I) (restrictTo J) :=
  fun _ _ e => funext fun n => congrFun e ⟨n.1, h n.2⟩

theorem restrict_union_determinedBy_pair (I J : Finset CoordSlot) : determinedBy (restrictTo (I ∪ J)) (pair2 (restrictTo I) (restrictTo J)) :=
  fun _ _ h => funext fun n => (Finset.mem_union.mp n.2).elim
    (fun hn => congrFun (congrArg Prod.fst h) ⟨n, hn⟩)
    fun hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩

theorem pair_determinedBy_restrict_union (I J : Finset CoordSlot) : determinedBy (pair2 (restrictTo I) (restrictTo J)) (restrictTo (I ∪ J)) :=
  fun _ _ h => Prod.ext (funext fun n => congrFun h ⟨n, Finset.mem_union_left J n.2⟩)
    (funext fun n => congrFun h ⟨n, Finset.mem_union_right I n.2⟩)

theorem determinedBy_restrict_of_dependsOn {Γ : Type} {Z : SampleDomain → Γ} (h : DependsOn Z (I : Set CoordSlot)) :
    determinedBy Z (restrictTo I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

variable {K : Type} [Field K] {W : EquivariantModel K}

private theorem top_path_refines_index (I : Finset CoordSlot) : (PartitionPath.negStep (⊤ : ConfigPartition CoordSlot) I).AdaptedTo I := by
  classical exact PartitionPath.supported_negative_step le_top

theorem supported_index_element (I : Finset CoordSlot) : SupportedOn I (indexElement W I) := supported_of_adapted_path (top_path_refines_index I)

theorem index_element_in_fixed_polar (I : Finset CoordSlot) : InFixedPolar (indexElement W I) := polar_of_adapted_path ⟨I, top_path_refines_index I⟩

theorem smul_indexElement_of_renaming {g : RenamingGroup} (hg : Renaming g.1 I) : g • indexElement W I = indexElement W I := by
  classical
  rw [indexElement, smul_F_of_adapted g ⟨I, top_path_refines_index I⟩]
  congr 1; funext t; simp only [PartitionPath.move, PartitionPath.negStep]; split_ifs
  exacts [by ext a b; unfold ConfigPartition.move; simp, by rw [top_inf_eq]; exact hg.agreeOn_move.2,
    by ext; simp only [Setoid.top_def]; trivial]

variable [W.IsDense] {u x : W.M.F}

theorem orthogonal_of_on (h : SupportedOn I x) : Orthogonal2 (partitionValue W (restrictTo I)) (indexElement W I) x :=
  (Filtration2.IsOpposite.compatible_iff_params_ok (partition_index_opposite I)).mp (SupportedOn.eval_pairing_cancels h)

theorem orthogonal_index_of_disjoint_support (h : SupportedOn J x) (hd : Disjoint I J) : Orthogonal2 (partitionValue W (restrictTo I)) (indexElement W I) x :=
  (Filtration2.IsOpposite.compatible_iff_params_ok (partition_index_opposite I)).mp fun a => cellSplit_of_disjointGenerated (SupportedOn.agreeOff h hd a)

omit [W.IsDense] in
private theorem supported_on_of_fixed_by_stabilizer {x : W.M.F} (hx : Invariant2 (restrictTo I) x) : SupportedOn I x :=
  fun g _ hg hd' => hx g (Renaming.rename_eq_of_disjoint hg hd'.symm (restrict_dependsOn _))

private theorem gram_box_index_le_union (hd : Disjoint I J) {u x : W.M.F} (hu : SupportedOn I u)
    (hx : SupportedOn I x) (θ : ℝ≥0) :
    pairing2 (box u (θ • indexElement W I)) x ≤ pairing2 (box u (θ • indexElement W (I ∪ J))) x := by
  have e := gram_box_smul_opposite (partition_index_opposite I) (orthogonal_of_on hu) (orthogonal_of_on hx) θ
  have hIndexJ : pairing2 x (indexElement W J) = 0 := by
    rw [inner_comm]; exact gram_eq_zero_of_disjoint_support hd.symm (index_element_in_fixed_polar J) (supported_index_element J) hx
  have growthLabelVertex : pairing2 x (partitionValue W (restrictTo I)) + pairing2 x (indexElement W I) = 0 := orthogonal_of_on hx
  have b1 := inner_box_left_of_compatible x u (θ • indexElement W (I ∪ J))
  have b2 := mul_le_mul_of_nonneg_left (inner_box_left_of_compatible x (indexElement W I) (indexElement W J)) θ.coe_nonneg
  rw [indexElement_disjoint_union hd, inner_smul_right2] at b1
  rw [indexElement_disjoint_union hd, e, inner_comm (box _ _), inner_comm u, inner_comm (partitionValue W (restrictTo I))]
  nlinarith

private theorem gram_box_union_le_index (hd : Disjoint I J) {u x : W.M.F} (hu : SupportedOn I u)
    (hx : Invariant2 (restrictTo (I ∪ J)) x) (θ : ℝ≥0) :
    pairing2 (box u (θ • indexElement W (I ∪ J))) x ≤ pairing2 (box u (θ • indexElement W I)) x := by
  have hxo : SupportedOn (I ∪ J) x := supported_on_of_fixed_by_stabilizer hx
  have e := gram_box_smul_opposite (partition_index_opposite (I ∪ J))
    (orthogonal_of_on fun g I' hg hd' => hu g I' hg (hd'.mono_left Finset.subset_union_left)) (orthogonal_of_on hxo) θ
  have growthLabelVertex : pairing2 x (partitionValue W (restrictTo (I ∪ J))) + pairing2 x (indexElement W (I ∪ J)) = 0 := orthogonal_of_on hxo
  have hpos : 0 ≤ pairing2 (partitionValue W (restrictTo J)) x :=
    gram_nonneg_of_le_self partition_equivariant_polar partition_element_le_self (coordinate_restriction_nondegenerate J) (Invariant2.fixed_by_finite_coord_stabilizer hx (Locality.loc_restrict _))
  have b1 := inner_box_left_of_compatible x u (θ • indexElement W I)
  have b2 := inner_box_left_of_compatible x (partitionValue W (restrictTo J)) (indexElement W (I ∪ J))
  rw [← indexElement_eq_box_union hd] at b2
  rw [inner_smul_right2] at b1
  have hScaledLe := mul_le_mul_of_nonneg_left b2 θ.coe_nonneg
  have hScaledGramNonneg : 0 ≤ (θ : ℝ) * pairing2 x (partitionValue W (restrictTo J)) := mul_nonneg θ.coe_nonneg (by rwa [inner_comm])
  rw [e, inner_comm (box _ _), inner_comm u, inner_comm (partitionValue W (restrictTo (I ∪ J)))]
  nlinarith

theorem stabilizerProj_shift_disjoint_union (hd : Disjoint I J) (hu : SupportedOn I u) (θ : ℝ≥0) :
    stabilizerProj (restrictTo (I ∪ J)) (u ⊞₂ θ • indexElement W (I ∪ J)) = stabilizerProj (restrictTo I) (u ⊞₂ θ • indexElement W I) := by
  obtain ⟨c₁, k₁⟩ : IsBoxCone {y : W.M.F | Invariant2 (restrictTo I) y} ∧ IsClosed _ := fixed_set_closed_subcone _
  obtain ⟨c₂, k₂⟩ : IsBoxCone {y : W.M.F | Invariant2 (restrictTo (I ∪ J)) y} ∧ IsClosed _ := fixed_set_closed_subcone _
  obtain ⟨cone, hKey⟩ := supported_on_closed_subcone (X := W.M.F) I
  set scaledBox := box u (θ • indexElement W I)
  have pc := subcone_projection_estimates c₂ k₂ (box u (θ • indexElement W (I ∪ J)))
  have pc₁ := subcone_projection_estimates c₁ k₁ scaledBox
  change proj {y : W.M.F | Invariant2 (restrictTo (I ∪ J)) y} _ = proj {y | Invariant2 (restrictTo I) y} scaledBox
  set p := proj {y : W.M.F | Invariant2 (restrictTo (I ∪ J)) y} _
  set p₁ := proj {y | Invariant2 (restrictTo I) y} scaledBox
  have hp₁ : Invariant2 (restrictTo (I ∪ J)) p₁ := Invariant2.mono pc₁.1 (pair_index_mutual_dependence Finset.subset_union_left)
  have hq : proj {y | SupportedOn I y} p = proj {y | Invariant2 (restrictTo I) y} p :=
    support_proj_eq_stabilizer_proj hd (restrict_dependsOn I) (restrict_dependsOn J) (Invariant2.mono pc.1 (restrict_union_determinedBy_pair I J))
  have hProj := subcone_projection_estimates cone hKey p
  have hsq := EquivariantIndependence.norm_sq_eq_proj_sq_add_dist_sq cone hKey p
  rw [hq] at hProj hsq
  set q := proj {y | Invariant2 (restrictTo I) y} p
  have s1 := gram_box_union_le_index hd hu pc.1 θ
  rw [pc.2.1] at s1
  have s2 := hProj.2.2.1 scaledBox (cone.box _ hu _ (cone.smul θ _ (supported_index_element I)))
  have hProjLe := pc₁.2.2.1 q (subcone_projection_estimates c₁ k₁ p).1
  have hInnerFour := inner_four_point_le p₁ 0 q 0
  simp only [gram_zero_left4, inner_zero_right2, sub_zero, add_zero] at hInnerFour
  change pairing2 p₁ q ≤ norm2 p₁ * norm2 q at hInnerFour
  have hProjSupported : SupportedOn I p₁ := stabilizer_proj_supported_on (restrict_dependsOn I) scaledBox
  have t1 := gram_box_index_le_union hd hu hProjSupported θ
  rw [pc₁.2.1] at t1
  have t2 := pc.2.2.1 p₁ hp₁
  rw [inner_comm p scaledBox, inner_comm q scaledBox] at s2
  have hqp : norm2 q ≤ norm2 p := by nlinarith [sq_nonneg (dist p q), normOf_nonneg q, normOf_nonneg p]
  have hpp : norm2 p ≤ norm2 p₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hqp (normOf_nonneg p₁), normOf_nonneg p, normOf_nonneg p₁]
  have hDistSqNonpos : dist p p₁ ^ 2 ≤ 0 := by
    nlinarith [dist_sq_eq_norm_sq_sub_inner p p₁, mul_le_mul hpp hpp (normOf_nonneg p) (normOf_nonneg p₁)]
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hDistSqNonpos (sq_nonneg _)))

theorem stabilizerProj_shift_of_subset (h : I ⊆ J) (hu : SupportedOn I u) (θ : ℝ≥0) :
    stabilizerProj (restrictTo J) (u ⊞₂ θ • indexElement W J) = stabilizerProj (restrictTo I) (u ⊞₂ θ • indexElement W I) := by
  have e := stabilizerProj_shift_disjoint_union (W := W) (J := J \ I) Finset.disjoint_sdiff hu θ
  rwa [Finset.union_sdiff_of_subset h] at e

theorem stabilizerProj_shift_support_indep (hI : SupportedOn I u) (hIndexJ : SupportedOn J u) (θ : ℝ≥0) :
    stabilizerProj (restrictTo I) (u ⊞₂ θ • indexElement W I) = stabilizerProj (restrictTo J) (u ⊞₂ θ • indexElement W J) :=
  (stabilizerProj_shift_of_subset Finset.subset_union_left hI θ).symm.trans (stabilizerProj_shift_of_subset Finset.subset_union_right hIndexJ θ)

theorem box_index_shift_disjoint_union (hd : Disjoint I J) {u₁ secondVolume : W.M.F} (h₁ : SupportedOn I u₁) (h₂ : SupportedOn J secondVolume)
    (θ : ℝ≥0) :
    (u₁ ⊞₂ secondVolume) ⊞₂ θ • indexElement W (I ∪ J) = (u₁ ⊞₂ θ • indexElement W I) ⊞₂ (secondVolume ⊞₂ θ • indexElement W J) := by
  have o (I : Finset CoordSlot) : box (θ • indexElement W I) (θ • partitionValue W (restrictTo I)) = 0 := by
    rw [box_comm]; exact smul_box_eq_zero (partition_index_opposite I) θ
  have hn := (orthogonal_index_of_disjoint_support (supported_index_element (W := W) I) hd.symm).smul θ
  rw [indexElement_disjoint_union hd, smul_box]
  exact box_interchange_of_orthogonal (o I) (o J) ((orthogonal_of_on h₁).symm.smul_left2 θ) ((orthogonal_index_of_disjoint_support h₂ hd).symm.smul_left2 θ)
    ((orthogonal_index_of_disjoint_support h₁ hd.symm).symm.smul_left2 θ) ((orthogonal_of_on h₂).symm.smul_left2 θ) (hn.symm.smul_left2 θ)

theorem dist_sq_stabilizerProj_box_le (hd : Disjoint I J) {u₁ secondVolume : W.M.F} (h₁ : SupportedOn I u₁) (h₂ : SupportedOn J secondVolume)
    (θ : ℝ≥0) (n₁ : InFixedPolar u₁) (n₁' : InFixedPolar (stabilizerProj (restrictTo I) (u₁ ⊞₂ θ • indexElement W I))) :
    dist (stabilizerProj (restrictTo (I ∪ J)) ((u₁ ⊞₂ secondVolume) ⊞₂ θ • indexElement W (I ∪ J)))
        (stabilizerProj (restrictTo I) (u₁ ⊞₂ θ • indexElement W I) ⊞₂ stabilizerProj (restrictTo J) (secondVolume ⊞₂ θ • indexElement W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • indexElement W I) (stabilizerProj (restrictTo I) (u₁ ⊞₂ θ • indexElement W I)) *
        norm2 (fixedProj (stabilizerProj (restrictTo J) (secondVolume ⊞₂ θ • indexElement W J))) := by
  have hloc := Locality.loc_restrict I
  rw [box_index_shift_disjoint_union hd h₁ h₂ θ, stabilizer_proj_eq_of_mutual_dep (restrict_union_determinedBy_pair I J) (pair_determinedBy_restrict_union I J)]
  exact dist_pair_proj_sq_le_of_disjoint hd (restrict_dependsOn I) (restrict_dependsOn J)
    ((supported_on_closed_subcone I).1.box _ h₁ _ ((supported_on_closed_subcone I).1.smul θ _ (supported_index_element I)))
    ((supported_on_closed_subcone J).1.box _ h₂ _ ((supported_on_closed_subcone J).1.smul θ _ (supported_index_element J)))
    (polar_box_smul_opposites (partition_index_opposite I) ⟨polar_partitionElement hloc, I, supported_on_of_fixed_by_stabilizer (partitionElement_fixedByStabilizer hloc)⟩
      ⟨index_element_in_fixed_polar I, I, supported_index_element I⟩ n₁ (SupportedOn.eval_pairing_cancels h₁) θ).2 n₁'

end AuxiliaryTheory.PrimeCoordinates.SupportedStabilizerProjections
