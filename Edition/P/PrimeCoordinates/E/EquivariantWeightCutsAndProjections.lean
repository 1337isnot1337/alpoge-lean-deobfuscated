/- Reading edition
Proves that projected weight cuts are equivariant and nonexpansive, bounds their
additivity defect for independent inputs, and establishes a partition bound for a related
projection.
-/

module

public import P.PrimeCoordinates.A.ApproximateShiftOrderAndStabilizerProjection
import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts
import P.PrimeCoordinates.S.SupportIndependentStabilizerProjection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] (W : EquivariantModel K) {Γ Δ Θ : Type}

open Classical in
def cut2 (θ : ℝ≥0) (u : W.M.F) : W.M.F :=
  if h : FixedByFiniteCoordStabilizer u then stabilizerProj (restrictTo h.choose) (u ⊞₂ θ • indexElement W h.choose) else u
open Classical in
def meet2 [Fintype Γ] [AddCommGroup Γ] (l : ℝ≥0) (y : (SampleDomain → Γ) → W.M.F) (E : SampleDomain → Γ) : W.M.F :=
  if h : ∃ E' : SampleDomain → Γ, Uniform2 (pair2 E E') then stabilizerProj E (y h.choose ⊞₂ l • partitionValue W fun ω => E ω + h.choose ω) else 0

variable {W} [W.IsDense]
private theorem weight_cut_eq_of_support {I : Finset CoordSlot} {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) (hI : SupportedOn I u) (θ : ℝ≥0) :
    cut2 W θ u = stabilizerProj (restrictTo I) (u ⊞₂ θ • indexElement W I) := by
  rw [cut2, dite_eq_left hu]
  exact SupportedStabilizerProjections.stabilizerProj_shift_support_indep (hu.choose_spec.supported_on_of_depends_on (SupportedStabilizerProjections.restrict_dependsOn _)) hI θ
omit [W.IsDense] in
private theorem FixedByFiniteCoordStabilizer.g {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) (g : RenamingGroup) : FixedByFiniteCoordStabilizer (g • u) :=
  let ⟨I, hI⟩ := hu
  (hI.smul g).fixed_by_finite_coord_stabilizer ((coordinate_restriction_nondegenerate I).1.rename2 g)
omit [W.IsDense] in
private theorem mutual_factor_of_ker_eq {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Setoid.ker Z = Setoid.ker Z') :
    determinedBy Z Z' ∧ determinedBy Z' Z := ⟨fun _ _ e => h.ge e, fun _ _ e => h.le e⟩

theorem smul_weight_cut (g : RenamingGroup) {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) (θ : ℝ≥0) : g • cut2 W θ u = cut2 W θ (g • u) := by
  obtain ⟨J, hIndexJ⟩ := g.2
  obtain ⟨I, hI⟩ := id hu
  have hg := hIndexJ.mono (Finset.subset_union_right (s₁ := I))
  have on := (hI.supported_on_of_depends_on (SupportedStabilizerProjections.restrict_dependsOn I)).mono (Finset.subset_union_left (s₂ := J))
  have target_matches := mutual_factor_of_ker_eq ((ker_rename g (restrictTo (I ∪ J))).trans (hg.move_coordinate_relations.1.trans (ker_restrict _).symm))
  rw [weight_cut_eq_of_support hu on, weight_cut_eq_of_support (hu.g g) (on.renaming hg), smul_stabilizer_proj, smul_box2, smul_comm, SupportedStabilizerProjections.smul_indexElement_of_renaming hg,
    stabilizer_proj_eq_of_mutual_dep target_matches.1 target_matches.2]
theorem signed_tail_eq_indicator_sub {B : SignedDigitExpansion} {T : SampleDomain → Γ} (hB : B.Is T) {u : W.M.F} (hu : Invariant2 T u) (θ : ℝ≥0) :
    cut2 W θ u = stabilizerProj T (u ⊞₂ θ • B.neg2 W) := by
  have plus := (hu.fixed_by_finite_coord_stabilizer hB.compare_of_coordinate_dependence).g B.g⁻¹
  have target_matches := mutual_factor_of_ker_eq ((ker_rename B.g (restrictTo B.I)).trans hB.symm)
  rw [← smul_inv_smul B.g (cut2 W θ u), smul_weight_cut _ (hu.fixed_by_finite_coord_stabilizer hB.compare_of_coordinate_dependence), weight_cut_eq_of_support plus (hu.on hB.ge), smul_stabilizer_proj, smul_box2,
    smul_inv_smul, smul_comm, stabilizer_proj_eq_of_mutual_dep target_matches.1 target_matches.2, SignedDigitExpansion.neg2]
theorem dist_weight_cut_le {u u' : W.M.F} (hu : FixedByFiniteCoordStabilizer u) (hu' : FixedByFiniteCoordStabilizer u') (θ : ℝ≥0) :
    dist (cut2 W θ u) (cut2 W θ u') ≤ dist u u' := by
  obtain ⟨I, hI⟩ := id hu
  obtain ⟨J, hIndexJ⟩ := id hu'
  rw [weight_cut_eq_of_support hu ((hI.supported_on_of_depends_on (SupportedStabilizerProjections.restrict_dependsOn I)).mono (Finset.subset_union_left (s₂ := J))),
    weight_cut_eq_of_support hu' ((hIndexJ.supported_on_of_depends_on (SupportedStabilizerProjections.restrict_dependsOn J)).mono (Finset.subset_union_right (s₁ := I)))]
  refine ((lipschitz_proj ((stabilizer_fixed_closed_subcone _).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2)).dist_le_mul _ _).trans ?_
  simpa using dist_box_eq_of_compatible u (θ • indexElement W (I ∪ J)) u' (θ • indexElement W (I ∪ J))
theorem weight_cut_preserves_fixed {Z : SampleDomain → Γ} (hDataZ : Loc Z) {u : W.M.F} (hu : Invariant2 Z u) (θ : ℝ≥0) : Invariant2 Z (cut2 W θ u) :=
  fun g hg => by rw [smul_weight_cut g (hu.fixed_by_finite_coord_stabilizer hDataZ), hu g hg]

private theorem weight_cut_box_defect_projection {B : SignedDigitExpansion} {T₁ : SampleDomain → Γ} {Z : SampleDomain → Δ} (hB : B.Is T₁) (hDataZ : B.isLocalOffBlock Z) {u₁ secondVolume : W.M.F}
    (h₁ : Invariant2 T₁ u₁) (h₂ : Invariant2 Z secondVolume) (θ : ℝ≥0) (n₁ : InFixedPolar u₁) (n₁' : InFixedPolar (cut2 W θ u₁)) :
    dist (cut2 W θ (u₁ ⊞₂ secondVolume)) (cut2 W θ u₁ ⊞₂ cut2 W θ secondVolume) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • B.neg2 W) (cut2 W θ u₁) * norm2 (fixedProj (cut2 W θ secondVolume)) := by
  obtain ⟨A, hA⟩ := (hDataZ.1.rename2 B.g⁻¹).exists_generating_set
  have hLeRenameKer : agreeOff B.I ≤ Setoid.ker (rename2 B.g⁻¹ Z) := by
    rw [← CoordIndex.move_le_move_iff B.g.1, ker_rename, ← CoordIndex.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact hDataZ.2
  have hSmulSupportedOnI : SupportedOn B.I (B.g⁻¹ • u₁) := h₁.on hB.ge
  have hSmulSupportedOnDiff : SupportedOn (A \ B.I) (B.g⁻¹ • secondVolume) :=
    (h₂.smul B.g⁻¹).supported_on_of_depends_on (dependsOn_iff_kerOn.2 ((agree_on_sdiff A B.I).le.trans (sup_le hA hLeRenameKer)))
  have p₁ := h₁.fixed_by_finite_coord_stabilizer hB.compare_of_coordinate_dependence
  have p₂ := h₂.fixed_by_finite_coord_stabilizer hDataZ.1
  have p : FixedByFiniteCoordStabilizer (u₁ ⊞₂ secondVolume) := Invariant2.fixed_by_finite_coord_stabilizer ((stabilizer_fixed_closed_subcone _).1.box _ (h₁.mono (EquivariantIndependence.fst_factors_through_pair T₁ Z)) _
    (h₂.mono (EquivariantIndependence.snd_factors_through_pair T₁ Z))) (hB.compare_of_coordinate_dependence.pair2 hDataZ.1)
  have on : SupportedOn (B.I ∪ A \ B.I) (B.g⁻¹ • u₁ ⊞₂ B.g⁻¹ • secondVolume) := (supported_on_closed_subcone _).1.box
    _ (hSmulSupportedOnI.mono Finset.subset_union_left) _ (hSmulSupportedOnDiff.mono Finset.subset_union_right)
  have key := SupportedStabilizerProjections.dist_sq_stabilizerProj_box_le Finset.disjoint_sdiff hSmulSupportedOnI hSmulSupportedOnDiff θ (n₁.g _)
    (by rw [← weight_cut_eq_of_support (p₁.g _) hSmulSupportedOnI, ← smul_weight_cut _ p₁]; exact n₁'.g _)
  have neg : θ • indexElement W B.I = B.g⁻¹ • θ • B.neg2 W := by rw [smul_comm, SignedDigitExpansion.neg2, inv_smul_smul]
  rwa [← weight_cut_eq_of_support (smul_box2 B.g⁻¹ u₁ secondVolume ▸ p.g B.g⁻¹) on, ← weight_cut_eq_of_support (p₁.g _) hSmulSupportedOnI, ← weight_cut_eq_of_support (p₂.g _) hSmulSupportedOnDiff, ← smul_box2,
    ← smul_weight_cut _ p, ← smul_weight_cut _ p₁, ← smul_weight_cut _ p₂, neg, ← smul_box2, ← smul_box2, _root_.dist_smul, _root_.dist_smul,
    (fixed_proj_invariant_and_fixed _ _).1] at key
theorem weight_cut_box_defect_le [Fintype Γ] {T₁ : SampleDomain → Γ} {Z : SampleDomain → Δ} (hT : Uniform2 T₁) (h : Indep T₁ Z) {u₁ secondVolume : W.M.F}
    (h₁ : Invariant2 T₁ u₁) (h₂ : Invariant2 Z secondVolume) (θ : ℝ≥0) (n₁ : InFixedPolar u₁) (n₁' : InFixedPolar (cut2 W θ u₁)) :
    dist (cut2 W θ (u₁ ⊞₂ secondVolume)) (cut2 W θ u₁ ⊞₂ cut2 W θ secondVolume) ^ 2 ≤
      2 * (norm2 u₁ + θ * √(H T₁)) * norm2 (fixedProj (cut2 W θ secondVolume)) := by
  obtain ⟨B, hB, hDataZ⟩ := hT.exists_representative_of_blocks h
  refine (weight_cut_box_defect_projection hB hDataZ h₁ h₂ θ n₁ n₁').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (normOf_nonneg _))
  have neg : norm2 (B.neg2 W) = √(H T₁) := by
    rw [(norm_inner_dist_of_box_eq_zero B.of_equiv2).1, hB.top, ← normFromZero_partitionElement_sq (W := W) hT.1, Real.sqrt_sq (normOf_nonneg _)]
  have hDistTriangle := dist_triangle_left (u₁ ⊞₂ θ • B.neg2 W) 0 u₁
  rw [dist_self_box, normOf_smul, neg, add_comm] at hDistTriangle
  rw [signed_tail_eq_indicator_sub hB h₁]
  exact (dist_proj_le ((stabilizer_fixed_closed_subcone T₁).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone T₁).2) _ (stabilizer_fixed_closed_subcone T₁).1.zero).trans hDistTriangle
theorem weight_cut_scaled_partition_box [Fintype Γ] {T₁ : SampleDomain → Γ} {Z : SampleDomain → Δ} (hT : Uniform2 T₁) (h : Indep T₁ Z) {secondVolume : W.M.F} (h₂ : Invariant2 Z secondVolume)
    {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) : cut2 W θ (ϱ • partitionValue W T₁ ⊞₂ secondVolume) = (ϱ - θ) • partitionValue W T₁ ⊞₂ cut2 W θ secondVolume := by
  obtain ⟨B, hB, hDataZ⟩ := hT.exists_representative_of_blocks h
  have fix : ∀ c : ℝ≥0, Invariant2 T₁ (c • partitionValue W T₁) := fun c => (stabilizer_fixed_closed_subcone T₁).1.smul c _ (partitionElement_fixedByStabilizer hT.1)
  have level : ϱ • partitionValue W T₁ ⊞₂ θ • B.neg2 W = (ϱ - θ) • partitionValue W T₁ := by
    have := ((compatible_zero _ _).box_smul_add_and_cancel (B.of_equiv2 (W := W)) (ϱ - θ) θ).2
    rwa [tsub_add_cancel_of_le hθ, zero_box, zero_box, hB.top] at this
  have hShiftPartition : cut2 W θ (ϱ • partitionValue W T₁) = (ϱ - θ) • partitionValue W T₁ := by
    rw [signed_tail_eq_indicator_sub hB (fix ϱ), level]
    exact proj_eq_self ((stabilizer_fixed_closed_subcone T₁).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone T₁).2) (fix _)
  have key := weight_cut_box_defect_projection hB hDataZ (fix ϱ) h₂ θ ((polar_partitionElement hT.1).smul ϱ) (hShiftPartition ▸ (polar_partitionElement hT.1).smul _)
  rw [level, hShiftPartition, dist_self, mul_zero, zero_mul] at key
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm key (sq_nonneg _)))

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
private theorem smul_projected_shift {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E'))
    (g : RenamingGroup) : g • stabilizerProj E (y E' ⊞₂ l • partitionValue W fun ω => E ω + E' ω) =
      stabilizerProj (rename2 g E) (y (rename2 g E') ⊞₂ l • partitionValue W fun ω => rename2 g E ω + rename2 g E' ω) := by
  rw [smul_stabilizer_proj, smul_box2, hy g E' (nondegenerate_pair_iff.1 h).2.1, smul_comm,
    smul_partitionElement g (show Loc fun ω => E ω + E' ω from h.1.comp fun p => p.1 + p.2)]
  rfl
omit [W.IsDense] in
theorem projected_shift_eq_of_pair {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) :
    meet2 W l y E = stabilizerProj E (y E' ⊞₂ l • partitionValue W fun ω => E ω + E' ω) := by
  have ex : ∃ E' : SampleDomain → Γ, Uniform2 (pair2 E E') := ⟨E', h⟩
  obtain ⟨-, u₀, i₀⟩ := nondegenerate_pair_iff.1 ex.choose_spec
  obtain ⟨-, u, i⟩ := nondegenerate_pair_iff.1 h
  obtain ⟨g, move, keep⟩ := EquivariantIndependence.exists_renaming_of_fiberCount_eq u₀ u i₀.symm i.symm
  have := smul_projected_shift hy l ex.choose_spec g
  rw [move, keep] at this
  rw [meet2, dite_eq_left ex, ← this]
  exact ((subcone_projection_estimates (stabilizer_fixed_closed_subcone E).1 (stabilizer_fixed_closed_subcone E).2 _).1 g keep).symm
omit [W.IsDense] in
theorem projected_shift_equivariant {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (meet2 W l y) := fun g E hE => by
  obtain ⟨E', hEPrime, ind⟩ := exists_nondegenerate_indep Γ hE.1
  have h := nondegenerate_pair_iff.2 ⟨hE, hEPrime, ind.symm⟩
  rw [projected_shift_eq_of_pair hy l h, smul_projected_shift hy l h, projected_shift_eq_of_pair hy l (E := rename2 g E) (E' := rename2 g E') (h.rename2 g)]

private theorem partition_box_projected_shift {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {A D E' : SampleDomain → Γ} (t : EquivariantIndependence.GridBoundary A D E')
    (hEPrime : Uniform2 E') : l • partitionValue W D ⊞₂ meet2 W l y A =
      stabilizerProj (pair2 D A) (y E' ⊞₂ l • partitionValue W (pair2 D fun ω => A ω + E' ω)) := by
  have sum : determinedBy (fun ω => A ω + E' ω) (pair2 A E') := EquivariantIndependence.determined_comp (fun p : Γ × Γ => p.1 + p.2) (pair2 A E')
  have n := (polar_partitionElement (W := W) t.nondegD.1).smul l
  have hScaledPartitionFixed : Invariant2 D (l • partitionValue W D) := (stabilizer_fixed_closed_subcone D).1.smul l _ (partitionElement_fixedByStabilizer t.nondegD.1)
  have hYFixedByPair : Invariant2 (pair2 A E') (y E') := (hy.perm_apply_eq_of_fixes_torsion hEPrime).mono (EquivariantIndependence.snd_factors_through_pair A E')
  have hScaledPartitionPairFixed : Invariant2 (pair2 A E') (l • partitionValue W fun ω => A ω + E' ω) :=
    (stabilizer_fixed_closed_subcone _).1.smul l _ ((partitionElement_fixedByStabilizer (t.indep_right_pair.2.1.of_determined sum)).mono sum)
  rw [projected_shift_eq_of_pair hy l (nondegenerate_pair_iff.2 ⟨t.nondegA, hEPrime, t.indep_left_base⟩),
    ← pair_proj_box_of_indep t.indep_right_pair (EquivariantIndependence.fst_factors_through_pair A E') n hScaledPartitionFixed ((stabilizer_fixed_closed_subcone _).1.box _ hYFixedByPair _ hScaledPartitionPairFixed), box_comm (y E'),
    (dist_box_and_assoc_of_indep t.indep_right_pair n hScaledPartitionFixed hScaledPartitionPairFixed hYFixedByPair).2, ← smul_box, ← (partitionElement_pair_of_indep (t.indep_right_pair.mono (EquivariantIndependence.factors_through_self D) sum)).1, box_comm]
theorem projected_shift_le_scaled_partition {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Le (meet2 W l y) fun E => l • partitionValue W E := by
  intro E D h
  obtain ⟨hE, hD, ind⟩ := nondegenerate_pair_iff.1 h
  obtain ⟨E', hEPrime, hEPrimeAux⟩ := exists_nondegenerate_indep Γ h.1
  have t : EquivariantIndependence.GridBoundary E D E' := ⟨hE, hD, (hEPrimeAux.box_assoc2 ind).2.mono (EquivariantIndependence.factors_through_self E)
    (EquivariantIndependence.determined_comp Prod.swap (pair2 E' D)), (EquivariantIndependence.indep_snd_of_indep_pair hEPrimeAux).symm⟩
  have hPairAddEquiv : ∀ A : SampleDomain → Γ, determinedBy (pair2 D fun ω => A ω + D ω) (pair2 D A) ∧
      determinedBy (pair2 D A) (pair2 D fun ω => A ω + D ω) := fun A =>
    ⟨EquivariantIndependence.determined_comp (fun p : Γ × Γ => (p.1, p.2 + p.1)) (pair2 D A), fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))⟩
  have sum : (fun ω => E ω + D ω + E' ω) = fun ω => E ω + E' ω + D ω := funext fun _ => add_right_comm _ _ _
  rw [box_comm, box_comm (meet2 W l y E), partition_box_projected_shift hy l t hEPrime, partition_box_projected_shift hy l (t.left Prod.fst) hEPrime, sum,
    stabilizer_proj_eq_of_mutual_dep (hPairAddEquiv E).1 (hPairAddEquiv E).2, partitionElement_eq_of_refines (hPairAddEquiv fun ω => E ω + E' ω).1 (hPairAddEquiv _).2]

end AuxiliaryTheory.PrimeCoordinates
