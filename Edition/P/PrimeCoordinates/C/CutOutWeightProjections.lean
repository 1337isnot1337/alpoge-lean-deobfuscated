/- Reading edition
Studies projections onto stabilizer-fixed vectors that add a weighted unit, proving
equivariance, non-expansiveness, preservation of fixed loci, an approximate additivity
bound and a meet operation below scaled partitions.
-/

module

public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.PrimeCoordinates.I.IndependenceAndDeterminacy
import P.PrimeCoordinates.I.IndexedPartitionElementLocality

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
  if h : ∃ E' : SampleDomain → Γ, Uniform2 (pair2 E E') then
    stabilizerProj E (y h.choose ⊞₂ l • partitionValue W fun ω => E ω + h.choose ω) else 0

variable {W}

private theorem fixed_iff_of_ker_eq {Γ' Δ' : Type} {Z : SampleDomain → Γ'} {Z' : SampleDomain → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') {y : W.M.F} : Invariant2 Z y ↔ Invariant2 Z' y :=
  ⟨fun hy => Invariant2.mono hy fun _ _ e => Setoid.ker_def.1 (h.ge (Setoid.ker_def.2 e)),
    fun hy => Invariant2.mono hy fun _ _ e => Setoid.ker_def.1 (h.le (Setoid.ker_def.2 e))⟩

private theorem stabilizerProj_congr_ker {Γ' Δ' : Type} {Z : SampleDomain → Γ'} {Z' : SampleDomain → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') (v : W.M.F) : stabilizerProj Z v = stabilizerProj Z' v :=
  congrArg (CompleteCATZeroSpace.proj · v) (Set.ext fun _ => fixed_iff_of_ker_eq h)

private theorem normFromZero_smul2 (g : RenamingGroup) (x : W.M.F) : norm2 (g • x) = norm2 x := by
  have h0 := smul_nnreal_comm W g 0 (0 : W.M.F)
  simp only [MetricCone.zero_smul'] at h0
  simpa [norm2, h0] using _root_.dist_smul g x (0 : W.M.F)

private theorem fixed_restrict_union {I J : Finset CoordSlot} {x y : W.M.F} (hx : Invariant2 (restrictTo I) x)
    (hy : Invariant2 (restrictTo J) y) : Invariant2 (restrictTo (I ∪ J)) (x ⊞₂ y) := fun g hg => by
  rw [smul_box2, Invariant2.mono hx (SupportedStabilizerProjections.pair_index_mutual_dependence Finset.subset_union_left) g hg,
    Invariant2.mono hy (SupportedStabilizerProjections.pair_index_mutual_dependence Finset.subset_union_right) g hg]

private theorem supportedOn_of_fixed_restrict {I : Finset CoordSlot} {x : W.M.F} (hx : Invariant2 (restrictTo I) x) : SupportedOn I x :=
  Invariant2.supported_on_of_depends_on hx (SupportedStabilizerProjections.restrict_dependsOn I)

private theorem closed_convex_set_fixed_by_stabilizer {Γ' : Type} (Z : SampleDomain → Γ') : ClosedConvexSet {y : W.M.F | Invariant2 Z y} :=
  IsBoxCone.closed_convex_nonempty (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1 (stabilizer_fixed_closed_subcone (X := W.M.F) Z).2

private theorem fixed_smul2 {Z : SampleDomain → Δ} {x : W.M.F} (hx : Invariant2 Z x) (c : ℝ≥0) : Invariant2 Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

private theorem exists_disjoint_restrictions_of_indep [Fintype Γ] {T₁ : SampleDomain → Γ} {Z : SampleDomain → Δ} (hT : Uniform2 T₁)
    (h : Indep T₁ Z) : ∃ (g : RenamingGroup) (I J : Finset CoordSlot), Disjoint I J ∧
      partitionValue W T₁ = g • partitionValue W (restrictTo I) ∧ (∀ u : W.M.F, Invariant2 T₁ u → Invariant2 (restrictTo I) (g⁻¹ • u)) ∧
      ∀ u : W.M.F, Invariant2 Z u → Invariant2 (restrictTo J) (g⁻¹ • u) := by
  obtain ⟨B, hB, hDataZ⟩ := Uniform2.exists_representative_of_blocks hT h
  have hZ' : (SignedDigitExpansion.copySupport B.I).isLocalOffBlock (rename2 B.g⁻¹ Z) := by
    rw [← Locality.move_inv_eq_copySupport B]
    exact Locality.depends_off_block_move hDataZ _
  obtain ⟨J, hIndexJ⟩ := hZ'.1
  refine ⟨B.g, B.I, J \ B.I, Finset.disjoint_sdiff, by rw [← SignedDigitExpansion.Is.top hB, SignedDigitExpansion.decomposition_eq],
    fun u hu => Invariant2.mono (Invariant2.smul hu _)
      (SupportedStabilizerProjections.determinedBy_restrict_of_dependsOn (Locality.dependsOn_of_copySupport_is ?_)),
    fun u hu => Invariant2.mono (Invariant2.smul hu _) (SupportedStabilizerProjections.determinedBy_restrict_of_dependsOn (dependsOn_iff_kerOn.2 ?_))⟩
  · rw [← Locality.move_inv_eq_copySupport B]
    exact Locality.is_move hB _
  · show agreeOn (J \ B.I) ≤ _
    rw [agree_on_sdiff]
    exact sup_le (dependsOn_iff_kerOn.1 hIndexJ) hZ'.2

private theorem smul_stabilizerProj_rename [Fintype Γ] [AddCommGroup Γ] {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y)
    (l : ℝ≥0) {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) (g : RenamingGroup) :
    g • stabilizerProj E (y E' ⊞₂ l • partitionValue W fun ω => E ω + E' ω) =
      stabilizerProj (rename2 g E) (y (rename2 g E') ⊞₂ l • partitionValue W fun ω => rename2 g E ω + rename2 g E' ω) := by
  have hloc : Loc (fun ω => E ω + E' ω) := Loc.comp h.1 fun p : Γ × Γ => p.1 + p.2
  rw [smul_stabilizer_proj, smul_box2, hy g E' (nondegenerate_pair_iff.1 h).2.1, smul_comm g l, smul_partitionElement g hloc]
  rfl

private theorem determinedBy_pair_congr {Δ' Γ' Γ'' : Type} {D : SampleDomain → Δ'} {f : SampleDomain → Γ'} {f' : SampleDomain → Γ''}
    (h : ∀ ω ω', D ω = D ω' → (f ω = f ω' ↔ f' ω = f' ω')) :
    determinedBy (pair2 D f) (pair2 D f') ∧ determinedBy (pair2 D f') (pair2 D f) := by
  constructor <;> intro ω ω' he <;> simp only [pair2, Prod.mk.injEq] at he ⊢ <;>
    exact ⟨he.1, by simpa [h ω ω' he.1] using he.2⟩

variable [W.IsDense]

private theorem cut_out_eq_of_fixed_restrict {I : Finset CoordSlot} {u : W.M.F} (hu : Invariant2 (restrictTo I) u) (θ : ℝ≥0) :
    cut2 W θ u = stabilizerProj (restrictTo I) (u ⊞₂ θ • indexElement W I) := by
  have h : FixedByFiniteCoordStabilizer u := ⟨I, hu⟩
  simpa only [cut2, h, ↓reduceDIte] using
    SupportedStabilizerProjections.stabilizerProj_shift_support_indep (supportedOn_of_fixed_restrict h.choose_spec) (supportedOn_of_fixed_restrict hu) θ

theorem smul_weight_cut (g : RenamingGroup) {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) (θ : ℝ≥0) :
    g • cut2 W θ u = cut2 W θ (g • u) := by
  obtain ⟨I₀, h₀⟩ := hu
  obtain ⟨I₁, -, hg⟩ := Locality.exists_common_support (Locality.loc_restrict I₀) g
  have hRenaming : Renaming (g : Equiv.Perm SampleDomain) (I₀ ∪ I₁) := hg.mono Finset.subset_union_right
  have hFixed : Invariant2 (restrictTo (I₀ ∪ I₁)) u := Invariant2.mono h₀ (SupportedStabilizerProjections.pair_index_mutual_dependence Finset.subset_union_left)
  have hKernelEq : Setoid.ker (rename2 g (restrictTo (I₀ ∪ I₁))) = Setoid.ker (restrictTo (I₀ ∪ I₁)) :=
    (Renaming.agreeOn_move hRenaming).1
  rw [cut_out_eq_of_fixed_restrict hFixed, cut_out_eq_of_fixed_restrict ((fixed_iff_of_ker_eq hKernelEq).1 (Invariant2.smul hFixed g)),
    smul_stabilizer_proj, smul_box2, smul_comm g θ, SupportedStabilizerProjections.smul_indexElement_of_renaming hRenaming, stabilizerProj_congr_ker hKernelEq]

theorem signedStep_eq {B : SignedDigitExpansion} {T : SampleDomain → Γ} (hB : B.Is T) {u : W.M.F} (hu : Invariant2 T u) (θ : ℝ≥0) :
    cut2 W θ u = stabilizerProj T (u ⊞₂ θ • B.neg2 W) := by
  have hKernelEq : Setoid.ker (rename2 B.g (restrictTo B.I)) = Setoid.ker T := hB.symm
  have hFixedInv : Invariant2 (restrictTo B.I) (B.g⁻¹ • u) := by
    simpa [rename2, Equiv.Perm.inv_def, Function.comp_assoc] using
      Invariant2.smul ((fixed_iff_of_ker_eq hKernelEq).2 hu) B.g⁻¹
  rw [← smul_inv_smul B.g u, ← smul_weight_cut B.g ⟨B.I, hFixedInv⟩ θ, cut_out_eq_of_fixed_restrict hFixedInv, smul_stabilizer_proj, smul_box2,
    smul_comm B.g θ, stabilizerProj_congr_ker hKernelEq]
  rfl

theorem dist_weight_cut_le {u u' : W.M.F} (hu : FixedByFiniteCoordStabilizer u) (hu' : FixedByFiniteCoordStabilizer u') (θ : ℝ≥0) :
    dist (cut2 W θ u) (cut2 W θ u') ≤ dist u u' := by
  obtain ⟨⟨I, hI⟩, ⟨I', hI'⟩⟩ := And.intro hu hu'
  rw [cut_out_eq_of_fixed_restrict (I := I ∪ I') (Invariant2.mono hI (SupportedStabilizerProjections.pair_index_mutual_dependence Finset.subset_union_left)),
    cut_out_eq_of_fixed_restrict (I := I ∪ I') (Invariant2.mono hI' (SupportedStabilizerProjections.pair_index_mutual_dependence Finset.subset_union_right))]
  refine ((lipschitz_proj (closed_convex_set_fixed_by_stabilizer (restrictTo (I ∪ I')))).dist_le_mul _ _).trans ?_
  simpa using dist_box_eq_of_compatible u (θ • indexElement W (I ∪ I')) u' (θ • indexElement W (I ∪ I'))

theorem weight_cut_preserves_fixed {Z : SampleDomain → Γ} (hDataZ : Loc Z) {u : W.M.F} (hu : Invariant2 Z u) (θ : ℝ≥0) :
    Invariant2 Z (cut2 W θ u) := by
  intro g hg
  rw [smul_weight_cut g (Invariant2.fixed_by_finite_coord_stabilizer hu hDataZ) θ, hu g hg]

theorem weight_cut_box_defect_le [Fintype Γ] {T₁ : SampleDomain → Γ} {Z : SampleDomain → Δ} (hT : Uniform2 T₁) (h : Indep T₁ Z)
    {u₁ secondVolume : W.M.F} (h₁ : Invariant2 T₁ u₁) (h₂ : Invariant2 Z secondVolume) (θ : ℝ≥0) (n₁ : InFixedPolar u₁)
    (n₁' : InFixedPolar (cut2 W θ u₁)) : dist (cut2 W θ (u₁ ⊞₂ secondVolume)) (cut2 W θ u₁ ⊞₂ cut2 W θ secondVolume) ^ 2 ≤
      2 * (norm2 u₁ + θ * √(H T₁)) * norm2 (fixedProj (cut2 W θ secondVolume)) := by
  obtain ⟨g, I, J, hd, hF, hI, hIndexJ⟩ := exists_disjoint_restrictions_of_indep (W := W) hT h
  obtain ⟨v₁, rfl⟩ := MulAction.surjective g u₁
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g secondVolume
  have t₁ : Invariant2 (restrictTo I) v₁ := by simpa only [inv_smul_smul] using hI _ h₁
  have t₂ : Invariant2 (restrictTo J) v₂ := by simpa only [inv_smul_smul] using hIndexJ _ h₂
  have hu' : InFixedPolar v₁ := by simpa only [inv_smul_smul] using InFixedPolar.g n₁ g⁻¹
  have hc' : InFixedPolar (cut2 W θ v₁) := by
    simpa only [← smul_weight_cut g ⟨_, t₁⟩ θ, inv_smul_smul] using InFixedPolar.g n₁' g⁻¹
  rw [← smul_box2, ← smul_weight_cut g ⟨_, fixed_restrict_union t₁ t₂⟩ θ, ← smul_weight_cut g ⟨_, t₁⟩ θ, ← smul_weight_cut g ⟨_, t₂⟩ θ,
    ← smul_box2, _root_.dist_smul, (fixed_proj_invariant_and_fixed _ _).1, normFromZero_smul2, cut_out_eq_of_fixed_restrict (fixed_restrict_union t₁ t₂),
    cut_out_eq_of_fixed_restrict t₁, cut_out_eq_of_fixed_restrict t₂]
  rw [cut_out_eq_of_fixed_restrict t₁] at hc'
  have hn : norm2 (indexElement W I) = √(H T₁) := by
    rw [(norm_inner_dist_of_box_eq_zero (partition_index_opposite I)).1, ← normFromZero_smul2 g, ← hF, ← normFromZero_partitionElement_sq (W := W) hT.1,
      Real.sqrt_sq (show 0 ≤ norm2 (partitionValue W T₁) from dist_nonneg)]
  have hx : dist (v₁ ⊞₂ θ • indexElement W I) (stabilizerProj (restrictTo I) (v₁ ⊞₂ θ • indexElement W I)) ≤
      norm2 v₁ + θ * √(H T₁) := by
    refine (dist_proj_le (closed_convex_set_fixed_by_stabilizer (restrictTo I)) _ t₁).trans ?_
    rw [dist_comm, dist_self_box, normOf_smul, hn]
    linarith [show 0 ≤ norm2 v₁ from dist_nonneg]
  refine (SupportedStabilizerProjections.dist_sq_stabilizerProj_box_le hd (supportedOn_of_fixed_restrict t₁) (supportedOn_of_fixed_restrict t₂) θ hu' hc').trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx two_pos.le) dist_nonneg

theorem weight_cut_scaled_partition_box [Fintype Γ] {T₁ : SampleDomain → Γ} {Z : SampleDomain → Δ} (hT : Uniform2 T₁) (h : Indep T₁ Z)
    {secondVolume : W.M.F} (h₂ : Invariant2 Z secondVolume) {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) :
    cut2 W θ (ϱ • partitionValue W T₁ ⊞₂ secondVolume) = (ϱ - θ) • partitionValue W T₁ ⊞₂ cut2 W θ secondVolume := by
  obtain ⟨g, I, J, hd, hF, -, hIndexJ⟩ := exists_disjoint_restrictions_of_indep (W := W) hT h
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g secondVolume
  obtain ⟨d, rfl⟩ : ∃ d, ϱ = d + θ := ⟨ϱ - θ, (tsub_add_cancel_of_le hθ).symm⟩
  have hloc := Locality.loc_restrict I
  have hfix : ∀ c : ℝ≥0, Invariant2 (restrictTo I) (c • partitionValue W (restrictTo I)) := fun c g hg => by
    rw [smul_nnreal_comm, partitionElement_fixedByStabilizer hloc g hg]
  have hPolar : ∀ c : ℝ≥0, InFixedPolar (c • partitionValue W (restrictTo I)) := InFixedPolar.smul (polar_partitionElement hloc)
  have t₂ : Invariant2 (restrictTo J) v₂ := by simpa only [inv_smul_smul] using hIndexJ _ h₂
  have t := fixed_restrict_union (hfix (d + θ)) t₂
  have hw : (d + θ) • partitionValue W (restrictTo I) ⊞₂ θ • indexElement W I = d • partitionValue W (restrictTo I) := by
    have e := (Orthogonal2.box_smul_add_and_cancel (partition_index_opposite I)
      (show Orthogonal2 (partitionValue W (restrictTo I)) (indexElement W I) 0 by simp [MetricCone.Orthogonal2]) d θ).2
    simpa only [box_comm (0 : W.M.F), box_zero] using e
  have hw' : stabilizerProj (restrictTo I) ((d + θ) • partitionValue W (restrictTo I) ⊞₂ θ • indexElement W I) = d • partitionValue W (restrictTo I) := by
    rw [hw]; exact proj_eq_self (closed_convex_set_fixed_by_stabilizer (restrictTo I)) (hfix d)
  have key := SupportedStabilizerProjections.dist_sq_stabilizerProj_box_le hd (supportedOn_of_fixed_restrict (hfix (d + θ))) (supportedOn_of_fixed_restrict t₂) θ (hPolar _)
    (by rw [hw']; exact hPolar d)
  rw [hw', hw, dist_self, mul_zero, zero_mul] at key
  have e := eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm key (sq_nonneg _)))
  have e₁ : ∀ c : ℝ≥0, c • partitionValue W T₁ = g • (c • partitionValue W (restrictTo I)) := fun c => by rw [hF, smul_nnreal_comm]
  rw [add_tsub_cancel_right, e₁, e₁, ← smul_box2, ← smul_weight_cut g ⟨_, t⟩ θ, ← smul_weight_cut g ⟨_, t₂⟩ θ, ← smul_box2,
    cut_out_eq_of_fixed_restrict t, cut_out_eq_of_fixed_restrict t₂, e]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem projected_shift_eq_of_pair {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : SampleDomain → Γ}
    (h : Uniform2 (pair2 E E')) : meet2 W l y E = stabilizerProj E (y E' ⊞₂ l • partitionValue W fun ω => E ω + E' ω) := by
  have hex : ∃ E', Uniform2 (pair2 E E') := ⟨E', h⟩
  rw [meet2, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, hRenamed, hI⟩ := nondegenerate_pair_iff.1 h
  obtain ⟨-, hWitness2, hI₀⟩ := nondegenerate_pair_iff.1 hex.choose_spec
  obtain ⟨g, hg, hgSpec⟩ := EquivariantIndependence.exists_renaming_of_fiberCount_eq hWitness2 hRenamed (Indep.symm hI₀) (Indep.symm hI)
  have key := smul_stabilizerProj_rename hy l hex.choose_spec g
  obtain ⟨hc, hSetProp⟩ := fixed_set_closed_subcone (X := W.M.F) {g | rename2 g E = E}
  have hfix : Invariant2 E (stabilizerProj E (y hex.choose ⊞₂ l • partitionValue W fun ω => E ω + hex.choose ω)) :=
    (subcone_projection_estimates hc hSetProp _).1
  rw [hg, hgSpec] at key
  rw [← key, hfix g hgSpec]

omit [W.IsDense] in
theorem projected_shift_equivariant {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (meet2 W l y) := by
  intro g E hE
  obtain ⟨E', hRenamed, hI⟩ := exists_nondegenerate_indep Γ hE.1
  have h : Uniform2 (pair2 E E') := nondegenerate_pair_iff.2 ⟨hE, hRenamed, Indep.symm hI⟩
  have hg : Uniform2 (pair2 (rename2 g E) (rename2 g E')) := Uniform2.rename2 h g
  rw [projected_shift_eq_of_pair hy l h, projected_shift_eq_of_pair hy l hg, smul_stabilizerProj_rename hy l h g]

private theorem box_partition_element_eq_stabilizer_proj {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {C D E'' : SampleDomain → Γ}
    (hC : Uniform2 C) (hD : Uniform2 D) (hE : Uniform2 E'') (h₁ : Indep E'' (pair2 D C)) (h₂ : Indep D C) :
    (l • partitionValue W D) ⊞₂ meet2 W l y C =
      stabilizerProj (pair2 D C) (y E'' ⊞₂ l • partitionValue W (pair2 D fun ω => C ω + E'' ω)) := by
  have hIndepDPair : Indep D (pair2 C E'') := Indep.mono (Indep.box_assoc2 h₁ h₂).2
    (fun _ _ h => h) (fun _ _ h => by simp_all [pair2])
  have hp : Uniform2 (pair2 C E'') := nondegenerate_pair_iff.2 ⟨hC, hE, Indep.symm
    (Indep.mono h₁ (fun _ _ h => h) (fun _ _ h => by simp_all [pair2]))⟩
  have hS : determinedBy (fun ω => C ω + E'' ω) (pair2 C E'') := fun _ _ h => by simp_all [pair2]
  have hxD : InFixedPolar (l • partitionValue W D) := fun p hp => by
    rw [inner_smul_left2]; exact mul_nonpos_of_nonneg_of_nonpos l.2 (polar_partitionElement hD.1 p hp)
  have hLAct := fixed_smul2 (partitionElement_fixedByStabilizer (W := W) hD.1) l
  have hFixedY : Invariant2 (pair2 C E'') (y E'') :=
    Invariant2.mono (fun g hg => by rw [hy g E'' hE, hg]) (fun _ _ h => by simp_all [pair2])
  have hFixedSmul : Invariant2 (pair2 C E'') (l • partitionValue W fun ω => C ω + E'' ω) :=
    Invariant2.mono (fixed_smul2 (partitionElement_fixedByStabilizer (Loc.comp hp.1 fun q : Γ × Γ => q.1 + q.2)) l) hS
  rw [projected_shift_eq_of_pair hy l hp, ← (pair_proj_box_of_indep hIndepDPair (fun _ _ h => by simp_all [pair2]) hxD
    hLAct fun g hg => by rw [smul_box2, hFixedY g hg, hFixedSmul g hg]), box_comm (y E''),
    (dist_box_and_assoc_of_indep hIndepDPair hxD hLAct hFixedSmul hFixedY).2, box_comm,
    ← MetricCone.smul_box, (partitionElement_pair_of_indep (Indep.mono hIndepDPair (fun _ _ h => h) hS)).1]

theorem projected_shift_le_scaled_partition {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) :
    Le (meet2 W l y) fun E => l • partitionValue W E := by
  intro A D h
  obtain ⟨hA, hD, hAD⟩ := nondegenerate_pair_iff.1 h
  obtain ⟨E'', hE, hI⟩ := exists_nondegenerate_indep Γ h.1
  obtain ⟨hB, hBD⟩ : Uniform2 (fun ω => A ω + D ω) ∧ Indep (fun ω => A ω + D ω) D :=
    Indep.shearMatrix hA hAD (fun d => Equiv.addRight d)
  show (meet2 W l y fun ω => A ω + D ω) ⊞₂ l • partitionValue W D = meet2 W l y A ⊞₂ l • partitionValue W D
  rw [box_comm _ (l • partitionValue W D), box_comm (meet2 W l y A), box_partition_element_eq_stabilizer_proj hy l hA hD hE
      (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [pair2])) (Indep.symm hAD),
    box_partition_element_eq_stabilizer_proj hy l hB hD hE (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [pair2]))
      (Indep.symm hBD),
    stabilizer_proj_eq_of_mutual_dep (determinedBy_pair_congr fun ω ω' hd => by rw [hd, add_left_inj]).1
      (determinedBy_pair_congr fun ω ω' hd => by rw [hd, add_left_inj]).2,
    partitionElement_eq_of_refines (determinedBy_pair_congr fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).1
      (determinedBy_pair_congr fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).2]

end AuxiliaryTheory.PrimeCoordinates
