/- Reading edition
Establishes closed convexity and intersection identities for renaming fixed point sets and
bounds projection distances using subgroup displacements and squared distances.
-/

module
public import P.Analytic.L.LibraryRootAggregator
public import P.Auxiliary.L.LocalRenamingPermutationGroups
import P.Auxiliary.R.RestrictedStabilizerSubgroups

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ConeGeometry2
set_option warn.classDefReducibility false
universe u

variable {X : Type} [MetricSpace X] [CompleteCATZeroSpace X] [MulAction (finiteRenamingGroup CoordSlot) X] [IsIsometricSMul (finiteRenamingGroup CoordSlot) X]

abbrev renamingFixedPoints (X : Type) [MulAction (finiteRenamingGroup CoordSlot) X] (Z : ConfigPartition CoordSlot) : Set X := MulAction.fixedPoints (diagonal_equalizer_stable Z) X
omit [MetricSpace X] [CompleteCATZeroSpace X] [IsIsometricSMul (finiteRenamingGroup CoordSlot) X] in
private theorem mem_subgroup_fixedPoints_iff {H : Subgroup (finiteRenamingGroup CoordSlot)} {p : X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p :=
  ⟨fun hp g hg => hp ⟨g, hg⟩, fun hp g => hp g g.2⟩
omit [MetricSpace X] [CompleteCATZeroSpace X] [IsIsometricSMul (finiteRenamingGroup CoordSlot) X] in
private theorem subgroup_fixedPoints_antitone {H H' : Subgroup (finiteRenamingGroup CoordSlot)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => mem_subgroup_fixedPoints_iff.2 fun g hg => mem_subgroup_fixedPoints_iff.1 hp g (h hg)
private theorem subgroup_fixedPoints_closed_convex (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty) (H : Subgroup (finiteRenamingGroup CoordSlot)) :
    ClosedConvexSet (MulAction.fixedPoints H X) := by
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X (g : finiteRenamingGroup CoordSlot)⟩
  exact closed_convex_set_fixed_points2 (let ⟨x, hx⟩ := h; ⟨x, mem_subgroup_fixedPoints_iff.2 fun g _ => hx g⟩)
private theorem proj_smul_of_mem_iff {K K' : Set X} (hK : ClosedConvexSet K) (g : finiteRenamingGroup CoordSlot) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  rw [isometry_proj (isometry_smul X g) hK p]
  congr 1
  ext y
  rw [Set.image_smul, Set.mem_smul_set_iff_inv_smul_mem, ← e, smul_inv_smul]
private theorem smul_proj_fixedPoints_of_commute (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty) {H : Subgroup (finiteRenamingGroup CoordSlot)}
    {s : finiteRenamingGroup CoordSlot} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  have e : ∀ y, s • y ∈ MulAction.fixedPoints H X ↔ y ∈ MulAction.fixedPoints H X := fun y => by
    simp only [mem_subgroup_fixedPoints_iff]
    exact ⟨fun hy g hg => smul_left_cancel s (by rw [← mul_smul, comm g hg, mul_smul, hy g hg]),
      fun hy g hg => by rw [← mul_smul, ← comm g hg, mul_smul, hy g hg]⟩
  rw [← proj_smul_of_mem_iff (subgroup_fixedPoints_closed_convex h H) s e p, hp]
omit [CompleteCATZeroSpace X] in
private theorem dist_smul_le_of_conjugate_fixed {g s : finiteRenamingGroup CoordSlot} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have h1 := dist_triangle (s • q) (s • q'') q
  have h2 := dist_triangle ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) (s • q)
  rw [_root_.dist_smul, hs, dist_comm q] at h1
  rw [_root_.dist_smul, hq, ← mul_smul, inv_mul_cancel_right, mul_smul, _root_.dist_smul, dist_comm q] at h2
  linarith
private theorem proj_iInter_mem_fixedPoints_inter (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty) {I I' : Finset CoordSlot} {p : X}
    (hp : p ∈ renamingFixedPoints X (agreeOn I')) :
    proj (⋂ S, MulAction.fixedPoints (restrictedStabilizer I I' S) X) p ∈ renamingFixedPoints X (agreeOn (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (restrictedStabilizer I I' S) X).Nonempty :=
    let ⟨x, hx⟩ := h; ⟨x, Set.mem_iInter.2 fun S => mem_subgroup_fixedPoints_iff.2 fun g _ => hx g⟩
  have hq := proj_mem (ClosedConvexSet.iInter2 (fun S => subgroup_fixedPoints_closed_convex h _) ne) p
  have lim := (tendsto_iff_dist_tendsto_zero.1
    (tendsto_proj_iInter (fun S => subgroup_fixedPoints_closed_convex h _) (fun _ _ hST => subgroup_fixedPoints_antitone (restricted_stabilizer_mono hST)) ne p)).const_mul (4 : ℝ)
  rw [mul_zero] at lim
  refine mem_subgroup_fixedPoints_iff.2 fun g hg => dist_le_zero.1 (ge_of_tendsto' lim fun S => ?_)
  obtain ⟨s, hs, comm, S', hS'⟩ := exists_centralizing_conjugator S hg
  exact dist_smul_le_of_conjugate_fixed (mem_subgroup_fixedPoints_iff.1 (Set.mem_iInter.1 hq S') _ hS')
    (smul_proj_fixedPoints_of_commute h comm (mem_subgroup_fixedPoints_iff.1 hp s hs))
theorem proj_fixedPoints_eq_proj_inter (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty)
    (I I' : Finset CoordSlot) (p : X) (hp : p ∈ MulAction.fixedPoints (diagonal_equalizer_stable (agreeOn I')) X) :
    proj (MulAction.fixedPoints (diagonal_equalizer_stable (agreeOn I)) X) p =
      proj (MulAction.fixedPoints (diagonal_equalizer_stable (agreeOn (I ∩ I'))) X) p := by
  have hIntersectionAux := proj_iInter_mem_fixedPoints_inter (I := I) h hp
  have hSubsetFixedPoints : renamingFixedPoints X (agreeOn (I ∩ I')) ⊆ ⋂ S, MulAction.fixedPoints (restrictedStabilizer I I' S) X :=
    Set.subset_iInter fun S => subgroup_fixedPoints_antitone inf_le_left
  have hK := ClosedConvexSet.iInter2 (fun S => subgroup_fixedPoints_closed_convex h _) ⟨_, hSubsetFixedPoints hIntersectionAux⟩
  exact (proj_eq_of_subset_of_proj_mem (subgroup_fixedPoints_closed_convex h _) hK (Set.subset_iInter fun S => subgroup_fixedPoints_antitone (restricted_stabilizer_le_stabilizer S))
    (subgroup_fixedPoints_antitone (stabilizer_mono (agree_on_antitone Finset.inter_subset_left)) hIntersectionAux)).trans
    (proj_eq_of_subset_of_proj_mem (subgroup_fixedPoints_closed_convex h _) hK hSubsetFixedPoints hIntersectionAux).symm
theorem renamingFixedPoints_closed_convex (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty) (Z : ConfigPartition CoordSlot) : ClosedConvexSet (renamingFixedPoints X Z) :=
  subgroup_fixedPoints_closed_convex h (diagonal_equalizer_stable Z)
omit [MetricSpace X] [CompleteCATZeroSpace X] [IsIsometricSMul (finiteRenamingGroup CoordSlot) X] in
theorem renamingFixedPoints_antitone {Z Z' : ConfigPartition CoordSlot} (h : Z ≤ Z') : renamingFixedPoints X Z' ⊆ renamingFixedPoints X Z := subgroup_fixedPoints_antitone (stabilizer_mono h)
omit [MetricSpace X] [CompleteCATZeroSpace X] [IsIsometricSMul (finiteRenamingGroup CoordSlot) X] in
theorem renamingFixedPoints_agreeOn_empty : renamingFixedPoints X (agreeOn ∅) = MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X :=
  Set.ext fun _ => ⟨fun hp g => hp ⟨g, fun _ => funext fun n => (Finset.notMem_empty _ n.2).elim⟩,
    fun hp => mem_subgroup_fixedPoints_iff.2 fun g _ => hp g⟩
theorem renamingFixedPoints_agreeOn_inter (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty) (I I' : Finset CoordSlot) :
    renamingFixedPoints X (agreeOn I) ∩ renamingFixedPoints X (agreeOn I') = renamingFixedPoints X (agreeOn (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p ⟨h1, h2⟩ => ?_) (Set.subset_inter
    (renamingFixedPoints_antitone (agree_on_antitone Finset.inter_subset_left)) (renamingFixedPoints_antitone (agree_on_antitone Finset.inter_subset_right)))
  rw [← proj_eq_self (renamingFixedPoints_closed_convex h (agreeOn I)) h1, proj_fixedPoints_eq_proj_inter h I I' p h2]
  exact proj_mem (renamingFixedPoints_closed_convex h _) p
theorem dist_sq_proj_inter_le_add (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty) (I I' : Finset CoordSlot) (p : X) :
    dist p (proj (renamingFixedPoints X (agreeOn (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (renamingFixedPoints X (agreeOn I)) p) ^ 2 + dist p (proj (renamingFixedPoints X (agreeOn I')) p) ^ 2 := by
  have hb := proj_mem (renamingFixedPoints_closed_convex h (agreeOn (I ∩ I'))) (proj (renamingFixedPoints X (agreeOn I')) p)
  rw [← proj_fixedPoints_eq_proj_inter h I I' _ (proj_mem (renamingFixedPoints_closed_convex h _) p)] at hb
  exact (pow_le_pow_left₀ dist_nonneg (dist_proj_le (renamingFixedPoints_closed_convex h _) p hb) 2).trans
    (dist_proj_sq_le (renamingFixedPoints_closed_convex h (agreeOn I)) p _)
theorem dist_proj_le_of_displacement_le (h : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty) (Z : ConfigPartition CoordSlot) (p : X) (r : ℝ)
    (hr : ∀ g ∈ diagonal_equalizer_stable Z, dist (g • p) p ≤ r) : dist p (proj (renamingFixedPoints X Z) p) ≤ r := by
  have : IsIsometricSMul (diagonal_equalizer_stable Z) X := ⟨fun g => isometry_smul X (g : finiteRenamingGroup CoordSlot)⟩
  obtain ⟨q, hq, hd⟩ := exists_fixedPoint_of_bounded_orbit (G := diagonal_equalizer_stable Z) p r fun g => hr g g.2
  exact (dist_proj_le (renamingFixedPoints_closed_convex h Z) p hq).trans ((dist_comm p q).trans_le hd)

end AuxiliaryTheory
