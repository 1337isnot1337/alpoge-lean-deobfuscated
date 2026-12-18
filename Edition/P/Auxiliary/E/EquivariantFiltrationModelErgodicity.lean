/- Reading edition
Builds equivariant filtration models with isometric renamings and entropy distance formulas.
Under the disjoint dimension product law and density of generated subspaces, doubling the
squared norm on disjoint supports forces invariant filtrations to have zero centered part.
-/

module

public import P.Auxiliary.G.GaussianFiltrationModelAxioms
public import P.AdditionalResults.S.SingleModuleReexportH
public import P.Auxiliary.I.IndependentFamiliesAndDistanceAddition
public import P.AdditionalResults.S.SingleModuleReexportA
public import P.Auxiliary.R.RenamingFixedPointProjections
import P.Auxiliary.N.NormalizedModelsAndSupportingBounds
import P.Auxiliary.I.IndependentPartitionSupportRenaming
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationApproximationAndMerging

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
  hActDim : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.relativeDimension (M := M) ((act.hom g).app ι S) = FiniteRankModel.relativeDimension S
  act_filtration_step : ∀ (g : finiteRenamingGroup CoordSlot) (x : PartitionPath CoordSlot) a, x.IsFinitelyAdapted → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : GaussianStepIntersections PartitionPath.IsFinitelyAdapted F
  normal : ∀ x x' : PartitionPath CoordSlot, x.IsFinitelyAdapted → x'.IsFinitelyAdapted → ∃ p q r, ∀ a b,
    FiniteRankModel.relativeDimension (M := M) ((F x).step a ⊓ (F x').step b) = gaussianQuadrant p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : PartitionPath CoordSlot), ξ ≠ 0 → x.IsFinitelyAdapted → F (x.rescaleTime ξ) = ξ • F x
  add : ∀ I I' (x x' : PartitionPath CoordSlot), x.AdaptedTo I → x'.AdaptedTo I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : PartitionPath CoordSlot), x.AdaptedTo I → F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (agreeOn I))) ⊞₂ F x
  dist_lift : ∀ (ϱ : ℝ≥0) I (x x' : PartitionPath CoordSlot), x.AdaptedTo I → x'.AdaptedTo I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : DisjointCopySystem m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → PartitionPath CoordSlot) (a : κ → ℝ), (∀ i j, (x i j).AdaptedTo (c.I j)) →
    FiniteRankModel.relativeDimension (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      FiniteRankModel.relativeDimension (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i)
        ((F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i)))

namespace EquivariantModel
variable {K : Type} [Field K] (A : EquivariantModel K)
def actOn (g : finiteRenamingGroup CoordSlot) (y : A.M.F) : A.M.F := FiniteRankModel.mapFiltration (A.act.hom g) (A.hActDim g Unit) y
theorem actOn_step (g : finiteRenamingGroup CoordSlot) (y : A.M.F) (a : ℝ) : (A.actOn g y).step a = (A.act.hom g).app Unit (y.step a) := rfl
theorem actOn_one (y : A.M.F) : A.actOn 1 y = y := Filtration2.ext (funext fun _ => A.act.one Unit _)
theorem actOn_mul (g h : finiteRenamingGroup CoordSlot) (y : A.M.F) : A.actOn (g * h) y = A.actOn g (A.actOn h y) :=
  Filtration2.ext (funext fun _ => A.act.mul g h Unit _)
instance : MulAction (finiteRenamingGroup CoordSlot) A.M.F where
  smul := A.actOn
  one_smul := A.actOn_one
  mul_smul := A.actOn_mul
theorem smul_eq_actOn (g : finiteRenamingGroup CoordSlot) (y : A.M.F) : g • y = A.actOn g y := rfl
theorem isometry_actOn (g : finiteRenamingGroup CoordSlot) : Isometry (A.actOn g) := FiniteRankModel.mapFiltration_isometry _ _
instance : IsIsometricSMul (finiteRenamingGroup CoordSlot) A.M.F := ⟨A.isometry_actOn⟩
theorem actOn_embed (g : finiteRenamingGroup CoordSlot) {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : A.actOn g (A.F x) = A.F (x.move g.1) :=
  Filtration2.ext (funext fun a => A.act_filtration_step g x a h)
theorem actOn_zero (g : finiteRenamingGroup CoordSlot) : A.actOn g 0 = 0 := FiniteRankModel.mapFiltration_zero _ _
theorem actOn_add (g : finiteRenamingGroup CoordSlot) (y z : A.M.F) : A.actOn g (y ⊞₂ z) = A.actOn g y ⊞₂ A.actOn g z :=
  FiniteRankModel.mapFiltration_add _ _ y z
theorem actOn_smul (g : finiteRenamingGroup CoordSlot) (ξ : ℝ≥0) (y : A.M.F) : A.actOn g (ξ • y) = ξ • A.actOn g y :=
  FiniteRankModel.mapFiltration_smul _ _ ξ y
theorem actOn_shift (g : finiteRenamingGroup CoordSlot) (y : A.M.F) (c : ℝ) : A.actOn g (y.translate2 c) = (A.actOn g y).translate2 c := rfl
theorem firstMoment_actOn (g : finiteRenamingGroup CoordSlot) (y : A.M.F) : (A.actOn g y).firstMoment = y.firstMoment := by
  rw [Filtration2.firstMoment, actOn, FiniteRankModel.marginalMeasure_mapFiltration, Filtration2.firstMoment]
theorem inner_actOn (g : finiteRenamingGroup CoordSlot) (y z : A.M.F) : pairing2 (A.actOn g y) (A.actOn g z) = pairing2 y z := FiniteRankModel.inner_mapFiltration _ _ y z
def basicSubs : Set (A.M.Sub Unit) := {U | ∃ x a, PartitionPath.IsFinitelyAdapted x ∧ U = (A.F x).step a}
def Generated {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := SubmoduleModel.Generated A.basicSubs ι S
theorem embed_base_eq_zero : A.F PartitionPath.zeroPath = 0 := (GaussianStepIntersections.normalized_model_identities A.mass finite_support_chain_closure A.chain).1
theorem top_mem_basicSubs : ⊤ ∈ A.basicSubs :=
  ⟨.zeroPath, 0, finite_support_chain_closure.zero, by rw [A.embed_base_eq_zero, Filtration2.zero_step, ite_eq_left le_rfl]⟩
theorem bot_mem_basicSubs : ⊥ ∈ A.basicSubs :=
  ⟨.zeroPath, 1, finite_support_chain_closure.zero, by rw [A.embed_base_eq_zero, Filtration2.zero_step, ite_eq_right one_pos.not_ge]⟩
theorem Generated.act2 {A : EquivariantModel K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.Generated S) (g : finiteRenamingGroup CoordSlot) :
    A.Generated ((A.act.hom g).app ι S) :=
  (A.act.hom g).generated_app (𝒰 := A.basicSubs) (𝒱 := A.basicSubs)
    (fun _ ⟨x, a, hx, e⟩ => .gen ⟨_, a, hx.move g.2, e ▸ A.act_filtration_step g x a hx⟩) h
theorem degree_norm_embed {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : (A.F x).firstMoment = 0 ∧ norm2 (A.F x) = x.norm :=
  have facts := (GaussianStepIntersections.normalized_model_identities A.mass finite_support_chain_closure A.chain).2.1 x h
  ⟨facts.1, facts.2.1⟩
theorem val_step_embed {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) (b : ℝ) : FiniteRankModel.relativeDimension ((A.F x).step b) = scaledGaussianTail x.norm b :=
  ((GaussianStepIntersections.normalized_model_identities A.mass finite_support_chain_closure A.chain).2.1 x h).2.2.1 b
theorem inner_embed_of_compatible {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (h : PartitionPath.ComparableOn I x x') :
    pairing2 (A.F x) (A.F x') = PartitionPath.quantileInner I x x' :=
  ((GaussianStepIntersections.normalized_model_identities A.mass finite_support_chain_closure A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem inner_embed_of_disjoint {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (h : x.AdaptedTo I) (h' : x'.AdaptedTo I')
    (hd : Disjoint I I') : pairing2 (A.F x) (A.F x') = 0 := by
  have sum := normOf_box_sq (A.F x) (A.F x')
  rw [← A.add I I' x x' h h' hd, (A.degree_norm_embed ⟨_, h.add h' hd⟩).2, (A.degree_norm_embed ⟨I, h⟩).2, (A.degree_norm_embed ⟨I', h'⟩).2,
    PartitionPath.norm_sq_add_of_disjoint h h' hd] at sum
  linarith
theorem embed_negPair (I : Finset CoordSlot) : Filtration2.IsOpposite (A.F (PartitionPath.F (agreeOn I))) (A.F (PartitionPath.negStep ⊤ I)) := by
  have lift := A.lift 1 I _ (PartitionPath.supported_negative_step le_top)
  rw [NNReal.coe_one, PartitionPath.lift_one_negative_step_top, A.embed_base_eq_zero, one_smul] at lift
  exact lift.symm
theorem embed_add_relation {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (h : x.AdaptedTo I) (h' : x'.AdaptedTo I')
    (hd : Disjoint I I') : Filtration2.CancelsOnSteps (A.F (PartitionPath.F (agreeOn I))) (A.F (PartitionPath.negStep ⊤ I)) (A.F (x.add x')) := by
  have top : (PartitionPath.F (agreeOn I)).AdaptedTo I := PartitionPath.supported_F le_rfl
  have top' : (PartitionPath.negStep ⊤ I).AdaptedTo I := PartitionPath.supported_negative_step le_top
  have chain := (h.compatible_lifts_and_steps le_rfl le_rfl).2
  rw [h.lift_zero] at chain
  have par : PairingSumZero (A.F (PartitionPath.F (agreeOn I))) (A.F (PartitionPath.negStep ⊤ I)) (A.F x) := by
    rw [PairingSumZero, A.inner_embed_of_compatible chain.1, A.inner_embed_of_compatible chain.2, PartitionPath.pairing_comm I x (.negStep ⊤ I), PartitionPath.pairing_negative_step_top h,
      PartitionPath.pairing_comm I x, add_neg_cancel]
  have par' : PairingSumZero (A.F (PartitionPath.F (agreeOn I))) (A.F (PartitionPath.negStep ⊤ I)) (A.F x') := by
    rw [PairingSumZero, A.inner_embed_of_disjoint h' top hd.symm, A.inner_embed_of_disjoint h' top' hd.symm, add_zero]
  rw [(A.embed_negPair I).cancelsOnSteps_iff_innerCancels, A.add I I' x x' h h' hd]
  exact par.box (A.embed_negPair I) par'
private theorem norm_sq_embed_coord {I : Finset CoordSlot} {Y : ConfigPartition CoordSlot} (h : Y.DependsOnlyOn I) : norm2 (A.F (PartitionPath.F Y)) ^ 2 = partitionEntropy I Y := by
  rw [(A.degree_norm_embed ⟨I, PartitionPath.supported_F h⟩).2, (PartitionPath.supported_F h).norm_sq_eq_pairing, (PartitionPath.compatible_F_and_pairing_of_le h le_rfl).2]
private theorem dist_sq_embed_of_le {I : Finset CoordSlot} {Y Y' : ConfigPartition CoordSlot} (h : Y.DependsOnlyOn I) (le : Y ≤ Y') :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ^ 2 = partitionEntropy I Y - partitionEntropy I Y' := by
  rw [dist_sq_eq_norm_sq_sub_inner, A.norm_sq_embed_coord h, A.norm_sq_embed_coord (h.trans le), A.inner_embed_of_compatible (PartitionPath.compatible_F_and_pairing_of_le h le).1,
    (PartitionPath.compatible_F_and_pairing_of_le h le).2]
  ring
private theorem inner_eq_zero_of_additive {I : Finset CoordSlot} {Y Y' : ConfigPartition CoordSlot} (h : Y.DependsOnlyOn I) (h' : Y'.DependsOnlyOn I)
    (e : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') : pairing2 (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) = 0 := by
  obtain ⟨g, I', hd, keep, on⟩ := PartitionRenaming.exists_move_to_disjoint_support h h' e
  rw [← A.inner_actOn g, A.actOn_embed g ⟨I, PartitionPath.supported_F h⟩, A.actOn_embed g ⟨I, PartitionPath.supported_F h'⟩, PartitionPath.move_F, PartitionPath.move_F, keep,
    A.inner_embed_of_disjoint (PartitionPath.supported_F h) (PartitionPath.supported_F on) hd]
theorem dist_embed_le_sqrt_sum {I : Finset CoordSlot} {Y Y' : ConfigPartition CoordSlot} (h : Y.DependsOnlyOn I) (h' : Y'.DependsOnlyOn I) :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ≤
      √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y') + √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y) := by
  rw [← A.dist_sq_embed_of_le (le_inf h h') inf_le_left, ← A.dist_sq_embed_of_le (le_inf h h') inf_le_right,
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, add_comm]
  exact dist_triangle_left _ _ _
theorem dist_sq_embed_of_comparable {I : Finset CoordSlot} {Y Y' : ConfigPartition CoordSlot} (h : Y.DependsOnlyOn I) (h' : Y'.DependsOnlyOn I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ^ 2 = 2 * partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y - partitionEntropy I Y' := by
  rcases hc with le | ge | e
  · rw [A.dist_sq_embed_of_le h le, inf_eq_left.2 le]
    ring
  · rw [dist_comm, A.dist_sq_embed_of_le h' ge, inf_eq_right.2 ge]
    ring
  · rw [dist_sq_eq_norm_sq_sub_inner, A.norm_sq_embed_coord h, A.norm_sq_embed_coord h', A.inner_eq_zero_of_additive h h' e, e]
    ring
private def generatedOver (I : Finset CoordSlot) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted A.F I) ι S
private theorem generatedOver.mono {A : EquivariantModel K} {I J : Finset CoordSlot} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.generatedOver I S) (le : I ⊆ J) : A.generatedOver J S :=
  SubmoduleModel.Generated.mono (𝒰 := supportedSteps PartitionPath.IsFinitelyAdapted A.F I) (𝒱 := supportedSteps PartitionPath.IsFinitelyAdapted A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.mono2 le, e⟩) h
private theorem Generated.exists_generating_set {A : EquivariantModel K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.Generated S) :
    ∃ I, A.generatedOver I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, A.generatedOver I S) → (∃ I, A.generatedOver I T) →
      ∃ I, A.generatedOver I S ∧ A.generatedOver I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
private theorem exists_doubling_element (prod : DisjointDimensionProduct PartitionPath.IsFinitelyAdapted A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (cmFieldPropertiesProof : ∀ a, A.Generated (y.step a)) (mean : y.firstMoment = 0) : ∃ g, dist y (A.actOn g y) ^ 2 = 2 * norm2 y ^ 2 := by
  choose! J hIndexJ using fun (S : A.M.Sub Unit) (hS : A.Generated S) => hS.exists_generating_set
  obtain ⟨I', g, hd, -, hDisj, hCover⟩ := PartitionRenaming.exists_disjoint_support_renaming (fin.toFinset.biUnion J)
  have on : ∀ a, A.generatedOver (fin.toFinset.biUnion J) (y.step a) := fun a =>
    (hIndexJ _ (cmFieldPropertiesProof a)).mono (Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩))
  have hStep : ∀ a, A.generatedOver I' ((A.actOn g y).step a) := fun a =>
    (A.act.hom g).generated_app (𝒰 := supportedSteps PartitionPath.IsFinitelyAdapted A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move hDisj hCover, e ▸ A.act_filtration_step g x b hx⟩) (on a)
  have zero : ∀ I a, A.generatedOver I ((0 : A.M.F).step a) := fun I a => by
    rw [Filtration2.zero_step]
    split_ifs
    exacts [SubmoduleModel.Generated.top _, SubmoduleModel.Generated.bot _]
  have hDistSqAdd := FiniteRankModel.Indep.dist_sum_sq_eq_add (prod.indep_of_disjoint hd) (SubmoduleModel.closed_generated _) (SubmoduleModel.closed_generated _) A.mass on (zero _)
    (zero _) hStep (mean.trans Filtration2.first_moment_eq_zero2.symm)
  rw [box_zero, zero_box, dist_comm 0, ← norm2, ← norm2, ← inner_self (A.actOn g y), A.inner_actOn, inner_self] at hDistSqAdd
  exact ⟨g, hDistSqAdd.trans (two_mul _).symm⟩
theorem centerByFirstMoment_eq_zero_of_invariant (prod : DisjointDimensionProduct PartitionPath.IsFinitelyAdapted A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.Generated S' ∧ ValuedLattice.dist2 S S' < ε)
    (y : A.M.F) (h : ∀ g : finiteRenamingGroup CoordSlot, A.actOn g y = y) : y.centerByFirstMoment = 0 := by
  have mass : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass
  have fix : ∀ g, A.actOn g y.centerByFirstMoment = y.centerByFirstMoment := fun g => by rw [Filtration2.centerByFirstMoment, A.actOn_shift, h]
  refine normOf_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (normOf_nonneg _))
  obtain ⟨z, hzMem, fin, hGenSteps⟩ := Metric.dense_iff.1 (Filtration2.dense_finite_valued (𝒟 := {S | SubmoduleModel.Generated A.basicSubs Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) dense) y (ε / 3) (by positivity)
  have hDistCentered : dist z.centerByFirstMoment y.centerByFirstMoment ≤ ε / 3 := (Filtration2.dist_centerByFirstMoment_le mass z y).trans (Metric.mem_ball.1 hzMem).le
  obtain ⟨g, hDouble⟩ := A.exists_doubling_element prod (y := z.centerByFirstMoment) (fin.subset fun _ ⟨_, e⟩ => ⟨_, e⟩)
    (fun _ => hGenSteps _) (Filtration2.firstMoment_centerByFirstMoment mass z)
  have close : dist z.centerByFirstMoment (A.actOn g z.centerByFirstMoment) ≤ 2 * (ε / 3) := by
    have hDistEq : dist (A.actOn g z.centerByFirstMoment) y.centerByFirstMoment = dist z.centerByFirstMoment y.centerByFirstMoment := by rw [← (A.isometry_actOn g).dist_eq z.centerByFirstMoment, fix]
    linarith [dist_triangle_right z.centerByFirstMoment (A.actOn g z.centerByFirstMoment) y.centerByFirstMoment]
  have small : norm2 z.centerByFirstMoment ≤ dist z.centerByFirstMoment (A.actOn g z.centerByFirstMoment) :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (norm2 z.centerByFirstMoment)]) dist_nonneg).2
  have hTri := dist_triangle_left y.centerByFirstMoment 0 z.centerByFirstMoment
  simp only [norm2] at small ⊢
  linarith
end EquivariantModel

end AuxiliaryTheory
