/- Reading edition
Defines an imported model mapping into an equivariant model while preserving dimensions,
adapted paths and the group action. It transports all equivariant model axioms along this
map and shows such imports exist with surjective subobject images.
-/

module

public import P.Auxiliary.E.EquivariantModelPermutationAction

import P.Auxiliary.D.DimensionPreservingHomTransfer

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone

variable {K : Type} [Field K]
structure ImportedBelow (W : EquivariantModel K) where
  M : FiniteRankModel.{0} K
  φ : M.toSubmoduleModel.Hom W.M.toSubmoduleModel
  eval_pairing_cancels : FiniteRankModel.PreservesDim φ
  F : PartitionPath CoordSlot → M.F
  map_F : ∀ x : PartitionPath CoordSlot, x.IsFinitelyAdapted → FiniteRankModel.mapFiltration φ (eval_pairing_cancels Unit) (F x) = W.F x
  act : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι),
    φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)
namespace ImportedBelow
variable {W : EquivariantModel K} (b : ImportedBelow W)
theorem map_filtration_step {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) (a : ℝ) :
    b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by rw [← b.map_F x h]; rfl
theorem mapFiltration_injective : Function.Injective (FiniteRankModel.mapFiltration b.φ (b.eval_pairing_cancels Unit)) :=
  (FiniteRankModel.isometry_isoTransfer _ _).injective
theorem mass2 : b.M.mass2 = 1 := b.eval_pairing_cancels.mass2.symm.trans W.mass
theorem act_filtration_step (g : finiteRenamingGroup CoordSlot) (x : PartitionPath CoordSlot) (a : ℝ) (h : x.IsFinitelyAdapted) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a :=
  FiniteRankModel.PreservesDim.injective_apply_zero b.eval_pairing_cancels <| by
    rw [b.map_act, b.map_filtration_step h, W.act_filtration_step g x a h, b.map_filtration_step (chainClosure_reachable.move h g.2)]
theorem dim_step_inf_eq {x x' : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) (h' : x'.IsFinitelyAdapted) (a a' : ℝ) :
    FiniteRankModel.size2 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      FiniteRankModel.size2 (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.map_filtration_step h, ← b.map_filtration_step h', ← SubmoduleModel.Hom.app_inf, b.eval_pairing_cancels]
theorem chain_of_normal : GaussianStepIntersections PartitionPath.IsFinitelyAdapted b.F := fun I x x' hx hx' => by
  simpa only [b.dim_step_inf_eq hx hx'] using W.chain I x x' hx hx'
theorem exists_gaussian_dim (x x' : PartitionPath CoordSlot) (h : x.IsFinitelyAdapted) (h' : x'.IsFinitelyAdapted) : ∃ p q r, ∀ a a',
    FiniteRankModel.size2 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = gaussianQuadrant p q r a a' := by
  simpa only [b.dim_step_inf_eq h h'] using W.normal x x' h h'
theorem map_rescaleTime (ξ : ℝ≥0) (x : PartitionPath CoordSlot) (hξ : ξ ≠ 0) (h : x.IsFinitelyAdapted) :
    b.F (x.rescaleTime ξ) = ξ • b.F x := b.mapFiltration_injective <| by
  rw [b.map_F _ (chainClosure_reachable.scale h (NNReal.coe_pos.2 hξ.bot_lt)), FiniteRankModel.isoTransfer_smul,
    b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (h : x.AdaptedTo I) (h' : x'.AdaptedTo I')
    (hd : Disjoint I I') : b.F (x.add x') = b.F x ⊞₂ b.F x' := b.mapFiltration_injective <| by
  rw [FiniteRankModel.isoTransfer_add, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F x ⟨I, h⟩, b.map_F x' ⟨I', h'⟩,
    W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x : PartitionPath CoordSlot) (h : x.AdaptedTo I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (PartitionPath.F (agreeOn I))) ⊞₂ b.F x := b.mapFiltration_injective <| by
  rw [FiniteRankModel.isoTransfer_add, FiniteRankModel.isoTransfer_smul, b.map_F x ⟨I, h⟩, b.map_F _ ⟨I, h.lift ϱ.coe_nonneg⟩,
    b.map_F _ ⟨I, PartitionPath.supported_F le_rfl⟩, W.lift ϱ I x h]
theorem dist_filtration_eq {x x' : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) (h' : x'.IsFinitelyAdapted) :
    dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (FiniteRankModel.isometry_isoTransfer _ _).dist_eq]
theorem dist_lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (h : x.AdaptedTo I)
    (h' : x'.AdaptedTo I) : dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.dist_filtration_eq ⟨I, h.lift ϱ.coe_nonneg⟩ ⟨I, h'.lift ϱ.coe_nonneg⟩, W.dist_lift ϱ I x x' h h',
    b.dist_filtration_eq ⟨I, h⟩ ⟨I, h'⟩]
theorem dim_matrix_step_constraints_eq {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → PartitionPath CoordSlot}
    (h : ∀ i, (y i).IsFinitelyAdapted) (a : κ → ℝ) :
    FiniteRankModel.size2 (M := b.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((b.F (y i)).step (a i))) =
      FiniteRankModel.size2 (M := W.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.eval_pairing_cancels ρ, b.eval_pairing_cancels.app_iSup]
  simp only [SubmoduleModel.Hom.app_vectorImage, b.map_filtration_step (h _)]
theorem power2 {m : ℕ} (c : DisjointCopySystem m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → PartitionPath CoordSlot) (a : κ → ℝ) (h : ∀ i j, (x i j).AdaptedTo (c.I j)) :
    FiniteRankModel.size2 (M := b.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      FiniteRankModel.size2 (M := b.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i)
        ((b.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i))) :=
  (b.dim_matrix_step_constraints_eq v (fun i => (c.finite_support_pow_and_list_sum (h i)).1) a).trans <| (W.power c v x a h).trans
    (b.dim_matrix_step_constraints_eq v (fun i => (c.finite_support_pow_and_list_sum (h i)).2) a).symm
def transportModel : EquivariantModel K where
  M := b.M
  mass := b.mass2
  F := b.F
  act := b.act.toGroupAction2
  hActDim := b.act.size2
  act_filtration_step := b.act_filtration_step
  chain := b.chain_of_normal
  normal := b.exists_gaussian_dim
  scale := b.map_rescaleTime
  add := b.add
  lift := b.lift
  dist_lift := b.dist_lift
  power := b.power2
theorem mapFiltration_smul_group (g : finiteRenamingGroup CoordSlot) (y : b.transportModel.M.F) :
    FiniteRankModel.mapFiltration b.φ (b.eval_pairing_cancels Unit) (g • y) = g • FiniteRankModel.mapFiltration b.φ (b.eval_pairing_cancels Unit) y :=
  Filtration2.ext (funext fun a => b.map_act g Unit (y.step a))
theorem basicSubs_surj : ∀ U ∈ W.basicSubs, ∃ V ∈ b.transportModel.basicSubs, b.φ.app Unit V = U :=
  fun _ ⟨x, a, hx, e⟩ => ⟨(b.F x).step a, ⟨x, a, hx, rfl⟩, e ▸ b.map_filtration_step hx a⟩
theorem approxClosure_eq_univ_of_image_mem {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.approxClosure W.basicSubs ι) :
    b.transportModel.M.approxClosure b.transportModel.basicSubs ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => let ⟨_, hB, hd⟩ := h A ε hε
    let ⟨A', hA', e⟩ := FiniteRankModel.exists_generated_preimage2 b.φ b.basicSubs_surj hB
    ⟨A', hA', (FiniteRankModel.dist_app_of_preserves_dim b.φ (b.eval_pairing_cancels ι) A A').symm.trans_lt (e ▸ hd)⟩
end ImportedBelow
theorem exists_range_eq_approxClosure (W : EquivariantModel K) :
    ∃ b : ImportedBelow W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.approxClosure W.basicSubs ι := by
  classical
  have hF (x : PartitionPath CoordSlot) (hx : x.IsFinitelyAdapted) :
      W.F x ∈ Set.range (FiniteRankModel.mapFiltration (W.M.closureInclusion W.basicSubs) (FiniteRankModel.closureInclusion_preserves Unit)) := by
    rw [FiniteRankModel.range_filtrationMap_eq]; exact fun a => FiniteRankModel.generated_mem_approxClosure (SubmoduleModel.Generated.gen ⟨x, a, hx, rfl⟩)
  obtain ⟨act, hact⟩ := FiniteRankModel.GroupAction2.exists_restricted_action (𝒰 := W.basicSubs) (⟨W.act, W.hActDim⟩ : FiniteRankModel.GroupAction2 _ W.M)
    fun g U hU => FiniteRankModel.generated_mem_approxClosure (EquivariantModel.Generated.act2 (SubmoduleModel.Generated.gen hU) g)
  exact ⟨⟨W.M.gen W.basicSubs, W.M.closureInclusion W.basicSubs, FiniteRankModel.closureInclusion_preserves,
    fun x => if h : x.IsFinitelyAdapted then (hF x h).choose else 0,
    fun x hx => by simpa [hx] using (hF x hx).choose_spec, act, hact⟩,
    fun ι _ => FiniteRankModel.range_inclusion_eq_approxClosure⟩
end AuxiliaryTheory.PrimeCoordinates
