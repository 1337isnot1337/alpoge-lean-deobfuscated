/- Reading edition
Transfers filtration identities and Gaussian intersection formulas through a
dimension-preserving embedding and constructs an equivariant model whose image is the
approximation closure of the basic submodules.
-/

module

public import P.Auxiliary.E.EquivariantFiltrationModelErgodicity
import P.Auxiliary.D.DimensionPreservingMapsAndGenerators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {K : Type} [Field K]

structure EmbeddedModel (W : EquivariantModel K) where
  M : FiniteRankModel.{0} K
  φ : M.toSubmoduleModel.Hom W.M.toSubmoduleModel
  preservesDim : FiniteRankModel.PreservesDim φ
  F : PartitionPath CoordSlot → M.F
  map_F : ∀ x : PartitionPath CoordSlot, x.IsFinitelyAdapted → FiniteRankModel.mapFiltration φ (preservesDim Unit) (F x) = W.F x
  act : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι), φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)

namespace EmbeddedModel
variable {W : EquivariantModel K} (b : EmbeddedModel W)
theorem map_filtration_step {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) (a : ℝ) : b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by
  rw [← b.map_F x h, FiniteRankModel.mapFiltration_step]
theorem mapFiltration_injective : Function.Injective (FiniteRankModel.mapFiltration b.φ (b.preservesDim Unit)) := (FiniteRankModel.mapFiltration_isometry _ _).injective
theorem mass2 : b.M.mass2 = 1 := b.preservesDim.mass2.symm.trans W.mass
theorem act_filtration_step (g : finiteRenamingGroup CoordSlot) (x : PartitionPath CoordSlot) (a : ℝ) (h : x.IsFinitelyAdapted) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a := b.preservesDim.app_injective2 <| by
  rw [b.map_act, b.map_filtration_step h, b.map_filtration_step (h.move g.2), W.act_filtration_step g x a h]
theorem dim_step_inf_eq {x x' : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) (h' : x'.IsFinitelyAdapted) (a a' : ℝ) :
    FiniteRankModel.relativeDimension (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      FiniteRankModel.relativeDimension (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.preservesDim, b.φ.app_inf, b.map_filtration_step h, b.map_filtration_step h']
theorem gaussianStepIntersections : GaussianStepIntersections PartitionPath.IsFinitelyAdapted b.F := fun I x x' h h' hc p q r hp hq hr a a' =>
  (b.dim_step_inf_eq h h' a a').trans (W.chain I x x' h h' hc p q r hp hq hr a a')
theorem exists_gaussian_dim (x x' : PartitionPath CoordSlot) (h : x.IsFinitelyAdapted) (h' : x'.IsFinitelyAdapted) : ∃ p q r, ∀ a a',
    FiniteRankModel.relativeDimension (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = gaussianQuadrant p q r a a' := by
  simpa only [b.dim_step_inf_eq h h'] using W.normal x x' h h'
theorem map_rescaleTime (ξ : ℝ≥0) (x : PartitionPath CoordSlot) (hξ : ξ ≠ 0) (h : x.IsFinitelyAdapted) : b.F (x.rescaleTime ξ) = ξ • b.F x :=
  b.mapFiltration_injective <| by
    have plus : (x.rescaleTime ξ).IsFinitelyAdapted := h.imp fun _ hI => hI.rescaleTime (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ))
    rw [FiniteRankModel.mapFiltration_smul, b.map_F _ plus, b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (h : x.AdaptedTo I) (h' : x'.AdaptedTo I') (hd : Disjoint I I') :
    b.F (x.add x') = b.F x ⊞₂ b.F x' := b.mapFiltration_injective <| by
  rw [FiniteRankModel.mapFiltration_add, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F _ ⟨_, h⟩, b.map_F _ ⟨_, h'⟩, W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x : PartitionPath CoordSlot) (h : x.AdaptedTo I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (PartitionPath.F (agreeOn I))) ⊞₂ b.F x := b.mapFiltration_injective <| by
  rw [FiniteRankModel.mapFiltration_add, FiniteRankModel.mapFiltration_smul, b.map_F _ ⟨_, h.lift ϱ.coe_nonneg⟩, b.map_F _ ⟨I, PartitionPath.supported_F le_rfl⟩,
    b.map_F _ ⟨_, h⟩, W.lift ϱ I x h]
theorem dist_filtration_eq {x x' : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) (h' : x'.IsFinitelyAdapted) : dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (FiniteRankModel.mapFiltration_isometry _ _).dist_eq]
theorem dist_lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (h : x.AdaptedTo I) (h' : x'.AdaptedTo I) :
    dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.dist_filtration_eq ⟨_, h.lift ϱ.coe_nonneg⟩ ⟨_, h'.lift ϱ.coe_nonneg⟩, b.dist_filtration_eq ⟨_, h⟩ ⟨_, h'⟩,
    W.dist_lift ϱ I x x' h h']
theorem dim_matrix_step_constraints_eq {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → PartitionPath CoordSlot} (h : ∀ i, (y i).IsFinitelyAdapted) (a : κ → ℝ) :
    FiniteRankModel.relativeDimension (M := b.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((b.F (y i)).step (a i))) =
      FiniteRankModel.relativeDimension (M := W.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.preservesDim, b.preservesDim.app_iSup]
  simp only [b.φ.app_vectorImage, b.map_filtration_step (h _)]
theorem power2 {m : ℕ} (c : DisjointCopySystem m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → PartitionPath CoordSlot) (a : κ → ℝ) (h : ∀ i j, (x i j).AdaptedTo (c.I j)) :
    FiniteRankModel.relativeDimension (M := b.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      FiniteRankModel.relativeDimension (M := b.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i)
        ((b.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i))) := by
  rw [b.dim_matrix_step_constraints_eq v fun i => (c.finite_support_pow_and_list_sum (h i)).1, b.dim_matrix_step_constraints_eq v fun i => (c.finite_support_pow_and_list_sum (h i)).2, W.power c v x a h]

def transportModel : EquivariantModel K where
  M := b.M
  mass := b.mass2
  F := b.F
  act := b.act.toGroupAction2
  hActDim := b.act.preservesDimension
  act_filtration_step := b.act_filtration_step
  chain := b.gaussianStepIntersections
  normal := b.exists_gaussian_dim
  scale := b.map_rescaleTime
  add := b.add
  lift := b.lift
  dist_lift := b.dist_lift
  power := b.power2
theorem mapFiltration_smul_group (g : finiteRenamingGroup CoordSlot) (y : b.transportModel.M.F) :
    FiniteRankModel.mapFiltration b.φ (b.preservesDim Unit) (g • y) = g • FiniteRankModel.mapFiltration b.φ (b.preservesDim Unit) y :=
  Filtration2.ext (funext fun a => b.map_act g Unit (y.step a))
theorem basicSubs_surj : ∀ U ∈ W.basicSubs, ∃ V ∈ b.transportModel.basicSubs, b.φ.app Unit V = U := by
  rintro _ ⟨x, a, h, rfl⟩
  exact ⟨(b.F x).step a, ⟨x, a, h, rfl⟩, b.map_filtration_step h a⟩
theorem approxClosure_eq_univ_of_image_mem {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.approxClosure W.basicSubs ι) :
    b.transportModel.M.approxClosure b.transportModel.basicSubs ι = Set.univ := Set.eq_univ_of_forall fun S ε hε => by
  obtain ⟨B, hB, d⟩ := h S ε hε
  obtain ⟨B', hB', rfl⟩ := FiniteRankModel.exists_generated_preimage2 b.φ b.basicSubs_surj hB
  exact ⟨B', hB', (b.preservesDim.dist2 S B').symm.trans_lt d⟩
end EmbeddedModel

theorem exists_range_eq_approxClosure (W : EquivariantModel K) :
    ∃ b : EmbeddedModel W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.approxClosure W.basicSubs ι := by
  have hExistsGenWitness : ∀ x : PartitionPath CoordSlot, ∃ y : (W.M.gen W.basicSubs).F, x.IsFinitelyAdapted →
      FiniteRankModel.mapFiltration (W.M.closureInclusion W.basicSubs) (FiniteRankModel.closureInclusion_preserves Unit) y = W.F x := fun x => by
    by_cases h : x.IsFinitelyAdapted
    · obtain ⟨y, hy⟩ := (FiniteRankModel.range_filtrationMap_eq (M := W.M) (𝒰 := W.basicSubs)).ge
        fun a => FiniteRankModel.generated_mem_approxClosure (.gen ⟨x, a, h, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose F hF using hExistsGenWitness
  obtain ⟨act, hact⟩ := FiniteRankModel.GroupAction2.exists_restricted_action (𝒰 := W.basicSubs) ⟨W.act, W.hActDim⟩
    fun g _ hU => FiniteRankModel.generated_mem_approxClosure (EquivariantModel.Generated.act2 (.gen hU) g)
  exact ⟨⟨_, _, FiniteRankModel.closureInclusion_preserves, F, hF, act, hact⟩, fun _ _ => FiniteRankModel.range_inclusion_eq_approxClosure⟩

end AuxiliaryTheory.PrimeCoordinates
