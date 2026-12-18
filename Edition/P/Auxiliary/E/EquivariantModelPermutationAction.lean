/- Reading edition
Builds the isometric action of a finite renaming group on filtrations of an equivariant
model, proves it preserves means, Gram pairings and generated subspaces, and shows
invariant filtrations are centered at zero.
-/

module
public import P.Auxiliary.G.GaussianFiltrationModelAxiomsPart2
public import P.Analytic.S.SingleModuleReexportH
public import P.Auxiliary.C.ClosedSystemsAndDimensionIndependence
public import P.Analytic.S.SingleModuleReexportA
public import P.Auxiliary.R.RenamingFixedPointProjectionsPart2
import P.Auxiliary.P.PointModelAdditivityAndEntropy
import P.Auxiliary.R.RenamingsAndPartitionEntropy
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

structure EquivariantModel (K : Type) [Field K] where
  M : FiniteRankModel.{0} K
  mass : M.mass2 = 1
  F : PartitionPath CoordSlot → M.F
  act : SubmoduleModel.GroupAction2 (finiteRenamingGroup CoordSlot) M.toSubmoduleModel
  hActDim : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M := M) ((act.hom g).app ι S) = FiniteRankModel.size2 S
  act_filtration_step : ∀ (g : finiteRenamingGroup CoordSlot) (x : PartitionPath CoordSlot) a, x.IsFinitelyAdapted → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : GaussianStepIntersections PartitionPath.IsFinitelyAdapted F
  normal : ∀ x x' : PartitionPath CoordSlot, x.IsFinitelyAdapted → x'.IsFinitelyAdapted → ∃ p q r, ∀ a b,
    FiniteRankModel.size2 (M := M) ((F x).step a ⊓ (F x').step b) = gaussianQuadrant p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : PartitionPath CoordSlot), ξ ≠ 0 → x.IsFinitelyAdapted → F (x.rescaleTime ξ) = ξ • F x
  add : ∀ I I' (x x' : PartitionPath CoordSlot), x.AdaptedTo I → x'.AdaptedTo I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : PartitionPath CoordSlot), x.AdaptedTo I → F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (agreeOn I))) ⊞₂ F x
  dist_lift : ∀ (ϱ : ℝ≥0) I (x x' : PartitionPath CoordSlot), x.AdaptedTo I → x'.AdaptedTo I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : DisjointCopySystem m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → PartitionPath CoordSlot) (a : κ → ℝ), (∀ i j, (x i j).AdaptedTo (c.I j)) →
    FiniteRankModel.size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      FiniteRankModel.size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i)
        ((F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i)))

namespace EquivariantModel
variable {K : Type} [Field K] (A : EquivariantModel K)
def modularAction (g : finiteRenamingGroup CoordSlot) (y : A.M.F) : A.M.F := FiniteRankModel.mapFiltration (A.act.hom g) (A.hActDim g Unit) y
theorem actOn_step (g : finiteRenamingGroup CoordSlot) (y : A.M.F) (a : ℝ) : (A.modularAction g y).step a = (A.act.hom g).app Unit (y.step a) :=
  rfl
theorem actOn_one (y : A.M.F) : A.modularAction 1 y = y := Filtration2.ext (funext fun _ => A.act.one Unit _)
theorem actOn_mul (g h : finiteRenamingGroup CoordSlot) (y : A.M.F) : A.modularAction (g * h) y = A.modularAction g (A.modularAction h y) :=
  Filtration2.ext (funext fun _ => A.act.mul g h Unit _)
instance : MulAction (finiteRenamingGroup CoordSlot) A.M.F where
  smul := A.modularAction
  one_smul := A.actOn_one
  mul_smul := A.actOn_mul
theorem smul_eq_actOn (g : finiteRenamingGroup CoordSlot) (y : A.M.F) : g • y = A.modularAction g y := rfl
theorem isometry_actOn (g : finiteRenamingGroup CoordSlot) : Isometry (A.modularAction g) := FiniteRankModel.isometry_isoTransfer _ _
instance : IsIsometricSMul (finiteRenamingGroup CoordSlot) A.M.F := ⟨A.isometry_actOn⟩
theorem actOn_embed (g : finiteRenamingGroup CoordSlot) {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : A.modularAction g (A.F x) = A.F (x.move g.1) :=
  Filtration2.ext (funext fun a => A.act_filtration_step g x a h)
theorem actOn_zero (g : finiteRenamingGroup CoordSlot) : A.modularAction g 0 = 0 := FiniteRankModel.isoTransfer_zero _ _
theorem actOn_add (g : finiteRenamingGroup CoordSlot) (y z : A.M.F) : A.modularAction g (y ⊞₂ z) = A.modularAction g y ⊞₂ A.modularAction g z :=
  FiniteRankModel.isoTransfer_add _ _ y z
theorem actOn_smul (g : finiteRenamingGroup CoordSlot) (ξ : ℝ≥0) (y : A.M.F) : A.modularAction g (ξ • y) = ξ • A.modularAction g y :=
  FiniteRankModel.isoTransfer_smul _ _ ξ y
theorem actOn_shift (g : finiteRenamingGroup CoordSlot) (y : A.M.F) (c : ℝ) : A.modularAction g (y.translate2 c) = (A.modularAction g y).translate2 c :=
  Filtration2.ext rfl
theorem degree_actOn (g : finiteRenamingGroup CoordSlot) (y : A.M.F) : (A.modularAction g y).mean2 = y.mean2 := by
  unfold modularAction FiniteRankModel.mapFiltration; exact Filtration2.degree_map2 _ _ _ y
theorem inner_actOn (g : finiteRenamingGroup CoordSlot) (y z : A.M.F) : pairing2 (A.modularAction g y) (A.modularAction g z) = pairing2 y z :=
  FiniteRankModel.inner_isoTransfer _ _ y z
def basicSubs : Set (A.M.Sub Unit) := {U | ∃ x a, PartitionPath.IsFinitelyAdapted x ∧ U = (A.F x).step a}
def Generated {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := SubmoduleModel.Generated A.basicSubs ι S
theorem embed_base_eq_zero : A.F PartitionPath.zeroPath = 0 := (GaussianStepIntersections.normalized_model_identities A.mass chainClosure_reachable A.chain).1
theorem top_mem_basicSubs : ⊤ ∈ A.basicSubs :=
  ⟨_, 0, ⟨∅, PartitionPath.topPath_adapted⟩, by simp [A.embed_base_eq_zero, Filtration2.zero_step]⟩
theorem bot_mem_basicSubs : ⊥ ∈ A.basicSubs :=
  ⟨_, 1, ⟨∅, PartitionPath.topPath_adapted⟩, by simp [A.embed_base_eq_zero, Filtration2.zero_step]⟩
private theorem generated_app_of_maps_basic {𝒰 𝒰' : Set (A.M.Sub Unit)} (φ : A.M.toSubmoduleModel.Hom A.M.toSubmoduleModel)
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒰')
    {ι : Type} [Fintype ι] {S : A.M.Sub ι} (hS : SubmoduleModel.Generated 𝒰 ι S) : SubmoduleModel.Generated 𝒰' ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (h _ hU)
  | bot => rw [SubmoduleModel.Hom.app_bot]; exact .bot _
  | inf _ _ a b => rw [SubmoduleModel.Hom.app_inf]; exact a.inf b
  | sup _ _ a b => rw [SubmoduleModel.Hom.app_sup]; exact a.sup b
  | map t _ a => rw [SubmoduleModel.Hom.mapComm]; exact a.map t
  | comap t _ a => rw [SubmoduleModel.Hom.comapComm]; exact a.comap t
theorem Generated.act2 {A : EquivariantModel K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.Generated S) (g : finiteRenamingGroup CoordSlot) :
    A.Generated ((A.act.hom g).app ι S) :=
  generated_app_of_maps_basic A (𝒰 := A.basicSubs) (𝒰' := A.basicSubs) _
    (fun _ ⟨x, a, hx, e⟩ => ⟨_, a, hx.move g.2, by rw [e]; exact A.act_filtration_step g x a hx⟩) h
private abbrev GeneratedByPairIndices (I : Finset CoordSlot) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted A.F I) ι S
private theorem GeneratedByPairIndices.mono {A : EquivariantModel K} {I J : Finset CoordSlot} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.GeneratedByPairIndices I S) (le : I ⊆ J) : A.GeneratedByPairIndices J S :=
  generated_app_of_maps_basic A (𝒰 := supportedSteps PartitionPath.IsFinitelyAdapted A.F I) (𝒰' := supportedSteps PartitionPath.IsFinitelyAdapted A.F J) (SubmoduleModel.Hom.id2 _)
     (fun _ ⟨x, a, hx, hxI, e⟩ => ⟨x, a, hx, hxI.mono2 le, e⟩) h
private theorem Generated.exists_generating_set {A : EquivariantModel K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.Generated S) :
    ∃ I, A.GeneratedByPairIndices I S := by
  unfold Generated at h
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, e⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, SubmoduleModel.Generated.inf (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | sup _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, SubmoduleModel.Generated.sup (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | map t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, SubmoduleModel.Generated.map t a⟩
  | comap t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, SubmoduleModel.Generated.comap t a⟩
theorem degree_norm_embed {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : (A.F x).mean2 = 0 ∧ norm2 (A.F x) = x.norm :=
  ((GaussianStepIntersections.normalized_model_identities A.mass chainClosure_reachable A.chain).2.1 x h).imp_right And.left
theorem val_step_embed {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) (b : ℝ) : FiniteRankModel.size2 ((A.F x).step b) = scaledGaussianTail x.norm b :=
  ((GaussianStepIntersections.normalized_model_identities A.mass chainClosure_reachable A.chain).2.1 x h).2.2.1 b
theorem inner_embed_of_compatible {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (h : PartitionPath.ComparableOn I x x') :
    pairing2 (A.F x) (A.F x') = PartitionPath.quantileInner I x x' :=
  ((GaussianStepIntersections.normalized_model_identities A.mass chainClosure_reachable A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem inner_embed_of_disjoint {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (h : x.AdaptedTo I) (h' : x'.AdaptedTo I')
    (hd : Disjoint I I') : pairing2 (A.F x) (A.F x') = 0 := by
  have e := congrArg (norm2 · ^ 2) (A.add I I' x x' h h' hd)
  simp only [normOf_box_sq, (A.degree_norm_embed ⟨_, h.add h' hd⟩).2, (A.degree_norm_embed ⟨I, h⟩).2, (A.degree_norm_embed ⟨I', h'⟩).2,
    PartitionPath.norm_sq_add_of_disjoint h h' hd] at e
  linarith
theorem embed_negPair (I : Finset CoordSlot) : Filtration2.IsOpposite (A.F (PartitionPath.F (agreeOn I))) (A.F (PartitionPath.negStep ⊤ I)) := by
  have e := A.lift 1 I _ (PartitionPath.supported_negative_step le_top)
  rw [NNReal.coe_one, PartitionPath.lift_one_negative_step_top, A.embed_base_eq_zero, one_smul] at e
  exact e.symm
theorem embed_add_relation {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (h : x.AdaptedTo I) (h' : x'.AdaptedTo I')
    (hd : Disjoint I I') : Filtration2.CancelsOnSteps (A.F (PartitionPath.F (agreeOn I))) (A.F (PartitionPath.negStep ⊤ I)) (A.F (x.add x')) := by
  rw [(A.embed_negPair I).compatible_iff_params_ok, A.add I I' x x' h h' hd]
  have c := h.compatible_lifts_and_steps (ϱ := 0) (secondWeight := 0) le_rfl le_rfl
  rw [h.lift_zero] at c
  refine Orthogonal2.box (A.embed_negPair I) ?_ ?_
  · show pairing2 _ _ + pairing2 _ _ = 0
    rw [A.inner_embed_of_compatible c.2.1, A.inner_embed_of_compatible c.2.2, PartitionPath.pairing_comm I x, PartitionPath.pairing_comm I x,
      PartitionPath.pairing_negative_step_top h, add_neg_cancel]
  · show pairing2 _ _ + pairing2 _ _ = 0
    rw [A.inner_embed_of_disjoint h' c.2.1.2.1 hd.symm, A.inner_embed_of_disjoint h' c.2.2.2.1 hd.symm, add_zero]
private theorem dist_sq_embed_of_le {I : Finset CoordSlot} {Y Y' : ConfigPartition CoordSlot} (h : Y.DependsOnlyOn I) (le : Y ≤ Y') :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ^ 2 = partitionEntropy I Y - partitionEntropy I Y' := by
  have c := PartitionPath.compatible_F_and_pairing_of_le h le
  have c₁ := PartitionPath.compatible_F_and_pairing_of_le h le_rfl
  have c₂ := PartitionPath.compatible_F_and_pairing_of_le (h.trans le) le_rfl
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, A.inner_embed_of_compatible c.1, A.inner_embed_of_compatible c₁.1, A.inner_embed_of_compatible c₂.1, c.2, c₁.2, c₂.2]
  ring
private theorem inner_eq_zero_of_additive {I : Finset CoordSlot} {Y Y' : ConfigPartition CoordSlot} (h : Y.DependsOnlyOn I) (h' : Y'.DependsOnlyOn I)
    (e : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') : pairing2 (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) = 0 := by
  obtain ⟨k, I', hd, e, on⟩ := PartitionRenaming.exists_move_to_disjoint_support h h' e
  rw [← A.inner_actOn k, A.actOn_embed k ⟨I, PartitionPath.supported_F h⟩, A.actOn_embed k ⟨I, PartitionPath.supported_F h'⟩, PartitionPath.move_F, PartitionPath.move_F, e]
  exact A.inner_embed_of_disjoint (PartitionPath.supported_F h) (PartitionPath.supported_F on) hd
theorem dist_embed_le_sqrt_sum {I : Finset CoordSlot} {Y Y' : ConfigPartition CoordSlot} (h : Y.DependsOnlyOn I) (h' : Y'.DependsOnlyOn I) :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ≤
      √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y') + √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y) := by
  have hInfBound : (Y ⊓ Y').DependsOnlyOn I := le_inf h h'
  calc _ ≤ dist (A.F (PartitionPath.F (Y ⊓ Y'))) (A.F (PartitionPath.F Y)) +
        dist (A.F (PartitionPath.F (Y ⊓ Y'))) (A.F (PartitionPath.F Y')) := dist_triangle_left _ _ _
    _ = _ := by
      rw [← A.dist_sq_embed_of_le hInfBound inf_le_left, ← A.dist_sq_embed_of_le hInfBound inf_le_right, Real.sqrt_sq dist_nonneg,
        Real.sqrt_sq dist_nonneg, add_comm]
theorem dist_sq_embed_of_comparable {I : Finset CoordSlot} {Y Y' : ConfigPartition CoordSlot} (h : Y.DependsOnlyOn I) (h' : Y'.DependsOnlyOn I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ^ 2 = 2 * partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y - partitionEntropy I Y' := by
  rcases hc with le | le | e
  · rw [inf_eq_left.2 le, A.dist_sq_embed_of_le h le]; ring
  · rw [inf_eq_right.2 le, dist_comm, A.dist_sq_embed_of_le h' le]; ring
  · rw [dist_sq_eq_norm_sq_sub_inner, A.inner_eq_zero_of_additive h h' e, e, (A.degree_norm_embed ⟨I, PartitionPath.supported_F h⟩).2,
      (A.degree_norm_embed ⟨I, PartitionPath.supported_F h'⟩).2, (PartitionPath.supported_F h).norm_sq_eq_pairing,
      (PartitionPath.supported_F h').norm_sq_eq_pairing, (PartitionPath.compatible_F_and_pairing_of_le h le_rfl).2, (PartitionPath.compatible_F_and_pairing_of_le h' le_rfl).2]
    ring
private theorem exists_doubling_element (prod : DisjointDimensionProduct PartitionPath.IsFinitelyAdapted A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (cmFieldPropertiesProof : ∀ a, A.Generated (y.step a)) (mean : y.mean2 = 0) : ∃ g, dist y (A.modularAction g y) ^ 2 = 2 * norm2 y ^ 2 := by
  have : ∀ U : Set.range y.step, ∃ I, A.GeneratedByPairIndices I U.1 := fun ⟨_, a, e⟩ => by subst e; exact (cmFieldPropertiesProof a).exists_generating_set
  choose J hIndexJ using this
  have := fin.fintype
  obtain ⟨I', g, hd, -, h₁, h₂⟩ := PartitionRenaming.exists_disjoint_support_renaming (Finset.univ.sup J)
  have hy (a : ℝ) : A.GeneratedByPairIndices (Finset.univ.sup J) (y.step a) :=
    (hIndexJ ⟨_, a, rfl⟩).mono (Finset.le_sup (Finset.mem_univ _))
  have zero (I : Finset CoordSlot) (a : ℝ) : A.GeneratedByPairIndices I ((0 : A.M.F).step a) := by
    rw [← A.embed_base_eq_zero]; exact .gen ⟨_, a, ⟨∅, PartitionPath.topPath_adapted⟩, PartitionPath.topPath_adapted, rfl⟩
  have hz' (a : ℝ) : A.GeneratedByPairIndices I' ((A.modularAction g y).step a) :=
    A.generated_app_of_maps_basic (𝒰 := supportedSteps PartitionPath.IsFinitelyAdapted A.F (Finset.univ.sup J)) (𝒰' := supportedSteps PartitionPath.IsFinitelyAdapted A.F I') (A.act.hom g)
      (fun _ ⟨x, b, hx, hxI, e⟩ => ⟨_, b, hx.move g.2, hxI.move h₁ h₂,
      by rw [e]; exact A.act_filtration_step g x b hx⟩) (hy a)
  have := FiniteRankModel.Indep.dist_sum_sq_eq_add (z := 0) (y' := 0) (DisjointDimensionProduct.linear_independent_of_cover prod hd) (SubmoduleModel.closed_generated _)
    (SubmoduleModel.closed_generated _) A.mass hy (zero _) (zero _) hz' (by rw [mean, Filtration2.first_moment_eq_zero2])
  rw [box_zero, zero_box] at this
  refine ⟨g, this.trans ?_⟩
  have e : dist 0 (A.modularAction g y) = norm2 y := by rw [dist_comm, ← A.actOn_zero g]; exact (A.isometry_actOn g).dist_eq y 0
  rw [e]; show norm2 y ^ 2 + norm2 y ^ 2 = _; ring
theorem truncation_eq_zero_of_invariant (prod : DisjointDimensionProduct PartitionPath.IsFinitelyAdapted A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.Generated S' ∧ ValuedLattice.dist2 S S' < ε)
    (y : A.M.F) (h : ∀ g : finiteRenamingGroup CoordSlot, A.modularAction g y = y) : y.center2 = 0 := by
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass
  have fix (g : finiteRenamingGroup CoordSlot) : A.modularAction g y.center2 = y.center2 := by
    show A.modularAction g (y.translate2 _) = y.translate2 _; rw [actOn_shift, h]
  have D := Filtration2.dense_finite_valued (𝒟 := {S | A.Generated S}) (.gen A.top_mem_basicSubs) (.bot _) (fun _ a _ b => a.sup b) dense
  have key (ε : ℝ) (hε : 0 < ε) : norm2 y.center2 < 3 * ε := by
    obtain ⟨z, hz, fin, cmFieldPropertiesProof⟩ := Metric.dense_iff.1 D y ε hε
    obtain ⟨g, hg⟩ := A.exists_doubling_element (y := z.center2) prod
      (fin.subset (Set.range_subset_iff.2 fun a => Set.mem_range_self _)) (fun a => cmFieldPropertiesProof _) (Filtration2.degree_truncation hm z)
    have d : dist z.center2 y.center2 < ε := (Filtration2.dist_truncation_le hm z y).trans_lt hz
    have e := (A.isometry_actOn g).dist_eq y.center2 z.center2
    rw [fix] at e
    have t := dist_triangle z.center2 y.center2 (A.modularAction g z.center2)
    have t' := dist_triangle y.center2 z.center2 0
    have n : norm2 z.center2 ≤ 2 * dist z.center2 y.center2 := by
      nlinarith [dist_nonneg (x := z.center2) (y := A.modularAction g z.center2), dist_comm y.center2 z.center2,
        dist_nonneg (x := z.center2) (y := 0)]
    linarith [dist_comm y.center2 z.center2, (show dist z.center2 0 = norm2 z.center2 from rfl),
      (show dist y.center2 0 = norm2 y.center2 from rfl)]
  refine normOf_eq_zero.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) dist_nonneg)
  linarith [key (ε / 3) (by positivity)]
end EquivariantModel

end AuxiliaryTheory
