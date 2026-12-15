/- Reading edition
Using a ℚ-basis of a number field L, descends bounded subobjects and the finite group
action from a ℚ-model to its scalar extension, showing dimensions scale by the basis
cardinality and transport data descends.
-/

module
public import P.AuxiliaryBounds.S.ScalarExtensionDataStructure
public import P.AuxiliaryBounds.E.EquivariantScalarExtensions
public import P.Auxiliary.F.FiltrationStepTransportAndModels

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem card_index_cast_ne_zero (b : Module.Basis D ℚ L) : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem stack_isBoundedTensorSublattice (b : Module.Basis D ℚ L) {A : ArithmeticModel} {κ : Type} [Fintype κ] [DecidableEq κ]
    (U : A.M.Sub κ) : BoundedTensorSublattice b A (SubmoduleModel.Sub.stack fun _ : D => U) := by
  intro a
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.mp hy
  rw [SubmoduleModel.Sub.mem_pi2] at hx ⊢
  intro c
  have key : (fun k => act2 A.M.W (reg2 b (a • (1 : Matrix κ κ L))) x (k, c)) =
      ∑ c' : D, b.repr (a * b c') c • fun k => x (k, c') := by
    funext k
    simp [arithmeticAction_apply, Fintype.sum_prod_type, reg2, Matrix.one_apply, Finset.sum_apply, apply_ite, ite_apply,
      ite_smul, Finset.sum_ite_eq]
  rw [key]
  exact Submodule.sum_mem _ fun c' _ => Submodule.smul_mem _ _ (hx c')

namespace ScalarExtensionData

variable {b : Module.Basis D ℚ L} {A : ArithmeticModel} (H : ScalarExtensionData L b A)

theorem embed_le_embed_iff2 {κ : Type} [Fintype κ] {X Y : H.M.Sub κ} : H.e κ X ≤ H.e κ Y ↔ X ≤ Y := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (H.e κ) h⟩
  have : H.e κ (X ⊓ Y) = H.e κ X := by rw [map_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp (H.e_inj κ this)

def descendStack (κ : Type) [Fintype κ] (U : A.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.compatMap _ (stack_isBoundedTensorSublattice b U)).choose

theorem embed_descendStack {κ : Type} [Fintype κ] (U : A.M.Sub κ) : H.e κ (H.descendStack κ U) = SubmoduleModel.Sub.stack fun _ : D => U :=
  letI := Classical.decEq κ
  (H.compatMap _ (stack_isBoundedTensorSublattice b U)).choose_spec

theorem descendStack_inf {κ : Type} [Fintype κ] (U V : A.M.Sub κ) :
    H.descendStack κ (U ⊓ V) = H.descendStack κ U ⊓ H.descendStack κ V :=
  H.e_inj κ (by
    rw [map_inf, H.embed_descendStack, H.embed_descendStack, H.embed_descendStack]
    exact SubmoduleModel.Sub.pi_inf (fun _ => U) (fun _ => V))

theorem dim_descendStack {κ : Type} [Fintype κ] (U : A.M.Sub κ) : FiniteRankModel.size2 (H.descendStack κ U) = FiniteRankModel.size2 U := by
  have h := H.eqMap (H.descendStack κ U)
  rw [H.embed_descendStack, FiniteRankModel.dim_prod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ (card_index_cast_ne_zero b) h).symm

def descendStackOrderHom (κ : Type) [Fintype κ] : A.M.Sub κ →o H.M.Sub κ :=
  ⟨H.descendStack κ, fun U V h => H.embed_le_embed_iff2.mp (by
    rw [H.embed_descendStack, H.embed_descendStack]
    exact SubmoduleModel.Sub.pi_mono2 fun _ => h)⟩

theorem act_embed_isBoundedTensorSublattice (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ] [DecidableEq κ] (X : H.M.Sub κ) :
    BoundedTensorSublattice b A ((A.act.hom g).app (κ × D) (H.e κ X)) := fun a => by
  rw [← (A.act.hom g).mapComm]
  exact (A.act.hom g).mono (H.hAdmissible34 X a)

def descendAct (g : finiteRenamingGroup CoordSlot) (κ : Type) [Fintype κ] (X : H.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.compatMap _ (H.act_embed_isBoundedTensorSublattice g X)).choose

theorem embed_descendAct (g : finiteRenamingGroup CoordSlot) (κ : Type) [Fintype κ] (X : H.M.Sub κ) :
    H.e κ (H.descendAct g κ X) = (A.act.hom g).app (κ × D) (H.e κ X) :=
  letI := Classical.decEq κ
  (H.compatMap _ (H.act_embed_isBoundedTensorSublattice g X)).choose_spec

def descendActHom (g : finiteRenamingGroup CoordSlot) : H.M.toSubmoduleModel.Hom H.M.toSubmoduleModel where
  app κ _ :=
    { toFun := H.descendAct g κ
      map_sup' := fun X Y => H.e_inj κ (by simp only [map_sup, embed_descendAct])
      map_inf' := fun X Y => H.e_inj κ (by simp only [map_inf, embed_descendAct])
      map_top' := H.e_inj κ (by simp only [map_top, embed_descendAct])
      map_bot' := H.e_inj κ (by simp only [map_bot, embed_descendAct]) }
  mapComm t X := H.e_inj _ (by
    show H.e _ (H.descendAct g _ (X.map t)) = H.e _ ((H.descendAct g _ X).map t)
    rw [embed_descendAct, H.e_map, H.e_map, embed_descendAct, (A.act.hom g).mapComm])
  comapComm t X := H.e_inj _ (by
    show H.e _ (H.descendAct g _ (X.comap2 t)) = H.e _ ((H.descendAct g _ X).comap2 t)
    rw [embed_descendAct, H.baseCompat2, H.baseCompat2, embed_descendAct, (A.act.hom g).comapComm])

def descendGroupAction : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) H.M where
  hom := H.descendActHom
  one ι _ X := H.e_inj ι (by
    show H.e ι (H.descendAct 1 ι X) = H.e ι X
    rw [embed_descendAct, A.act.one])
  mul g h ι _ X := H.e_inj ι (by
    show H.e ι (H.descendAct (g * h) ι X) = H.e ι (H.descendAct g ι (H.descendAct h ι X))
    rw [embed_descendAct, embed_descendAct, embed_descendAct, A.act.mul])
  size2 g ι _ X := by
    show FiniteRankModel.size2 (H.descendAct g ι X) = FiniteRankModel.size2 X
    have h := H.eqMap (H.descendAct g ι X)
    rw [embed_descendAct, A.hActDim, H.eqMap] at h
    exact (mul_left_cancel₀ (card_index_cast_ne_zero b) h).symm

theorem embed_iSup {κ J : Type} [Fintype κ] [Fintype J] (X : J → H.M.Sub κ) :
    H.e κ (⨆ j, X j) = ⨆ j, H.e κ (X j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem embed_mapVector_descendStack {ρ : Type} [Fintype ρ] (w : ρ → L) (U : A.M.Sub Unit) :
    H.e ρ (SubmoduleModel.Sub.mapVector w (H.descendStack Unit U)) =
      ⨆ c : D, SubmoduleModel.Sub.mapVector (fun k : ρ × D => reg2 b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) U := by
  show H.e ρ ((H.descendStack Unit U).map _) = _
  rw [H.e_map, H.embed_descendStack]
  exact (FiniteRankModel.iSup_scaled_eq_map (fun k c => reg2 b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) fun _ => U).symm

theorem embed_iSup_mapVector_descendStack {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    H.e ρ (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) (H.descendStack Unit (U i))) =
      ⨆ p : κ × D, SubmoduleModel.Sub.mapVector (fun k => reg2 b v k p) (U p.1) := by
  rw [H.embed_iSup, iSup_prod]
  refine iSup_congr fun i => ?_
  rw [H.embed_mapVector_descendStack]
  rfl

theorem card_mul_dim_iSup_mapVector2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    (Fintype.card D : ℝ) * FiniteRankModel.size2 (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) (H.descendStack Unit (U i))) =
      FiniteRankModel.size2 (⨆ p : κ × D, SubmoduleModel.Sub.mapVector (fun k => reg2 b v k p) (U p.1)) := by
  rw [← H.eqMap, H.embed_iSup_mapVector_descendStack]

theorem descend_modelTransportData : A.toEquivariantModel.ModelTransportData H.M (H.descendStackOrderHom Unit) H.descendGroupAction where
  size2 U := H.dim_descendStack U
  top := H.e_inj Unit (by
    show H.e Unit (H.descendStack Unit ⊤) = H.e Unit ⊤
    rw [H.embed_descendStack, map_top, SubmoduleModel.Sub.pi_top])
  act g U := H.e_inj Unit (by
    show H.e Unit (H.descendAct g Unit (H.descendStack Unit U)) = H.e Unit (H.descendStack Unit ((A.act.hom g).app Unit U))
    rw [embed_descendAct, H.embed_descendStack, H.embed_descendStack, SubmoduleModel.Hom.app_pi])
  pair x x' _ _ a a' := by
    show val (H.descendStack Unit _ ⊓ H.descendStack Unit _) = val (_ ⊓ _)
    rw [← H.descendStack_inf, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, H.dim_descendStack]
  power := by
    intro m c ρ κ _ _ v x a hx
    apply mul_left_cancel₀ (card_index_cast_ne_zero b)
    exact (H.card_mul_dim_iSup_mapVector2 v fun i => (A.F (c.pow (x i))).step (a i)).trans
      ((A.power c (reg2 b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j).trans
        (H.card_mul_dim_iSup_mapVector2 v fun i => (A.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i)).symm)

end ScalarExtensionData

theorem ScalarExtensionData2.nonempty_of_card_le2 (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticModel) : Nonempty (ScalarExtensionData2 L b A) := by
  obtain ⟨H⟩ := ScalarExtensionData.nonempty_of_card_le2 L b A
  exact ⟨{
    W := H.descend_modelTransportData.transportModel
    e := H.e
    e_inj := H.e_inj
    eqMap := H.eqMap
    e_map := H.e_map
    baseCompat2 := H.baseCompat2
    hAdmissible34 := H.hAdmissible34
    compatMap := H.compatMap
    naturality2 := fun g κ _ X => H.embed_descendAct g κ X
    ext := H.descendStackOrderHom
    cellMap := fun U => H.embed_descendStack U
    filtrationStep := fun x a _ => Filtration2.step_map _ H.descend_modelTransportData.size2 H.descend_modelTransportData.top _ _ }⟩

end ZeroEstimates.Field
