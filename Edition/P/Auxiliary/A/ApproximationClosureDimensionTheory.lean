/- Reading edition
Defines the approximation closure of generated subspaces in a dimension theory, builds the
closed subtheory with a dimension-preserving inclusion, and proves density, uniqueness of
homomorphisms and lifting of group actions.
-/

module

public import P.Auxiliary.G.GroupActionsOnFiltrationSpaces
import P.Auxiliary.S.SubmoduleSystemDimensionFormulas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R]
def approxClosure (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, SubmoduleModel.Generated 𝒰 ι B ∧ ValuedLattice.dist2 A B < ε}

private theorem isClosedFamily_approxClosure (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) :
    SubmoduleModel.IsClosedFamily (M := M.toSubmoduleModel) fun ι _ => M.approxClosure 𝒰 ι :=
  closure_isClosedFamily (SubmoduleModel.generated_closed 𝒰)

theorem isSubmoduleSystem_approxClosure (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) : IsSubmoduleSystem R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.approxClosure 𝒰 ι} :=
  (isClosedFamily_approxClosure M 𝒰).isSubmoduleSystem
def closureSystem (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) : SubmoduleModel.{u} R :=
  SubmoduleModel.of_dist_le2 M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.approxClosure 𝒰 ι})
    (isSubmoduleSystem_approxClosure M 𝒰)
theorem isMeasuredSystem_closure (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) :
    IsMeasuredSystem (closureSystem M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  isMeasuredSystem_projection (isClosedFamily_approxClosure M 𝒰)
theorem isStrictCompleteFinite_closure (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) : IsStrictCompleteFinite
    (MeasuredSystem.of_dist_le2 (closureSystem M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
      (isMeasuredSystem_closure M 𝒰)) :=
  subsystem_isStrictCompleteFinite (isClosedFamily_approxClosure M 𝒰) fun _ _ => (ValuedLattice.valClosure_idem _).subset
def gen (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) : FiniteRankModel.{u} R := FiniteRankModel.of_dist_le2
  (MeasuredSystem.of_dist_le2 (closureSystem M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
    (isMeasuredSystem_closure M 𝒰))
  (isStrictCompleteFinite_closure M 𝒰)
def closureInclusion (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).toSubmoduleModel.Hom M.toSubmoduleModel where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  mapComm _ _ := rfl
  comapComm _ _ := rfl
section Gen
variable {M : FiniteRankModel.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem closureInclusion_preserves : PreservesDim (M.closureInclusion 𝒰) := of_rel_eq fun _ _ _ _ => rfl
theorem generated_mem_approxClosure {A : M.Sub ι} (h : SubmoduleModel.Generated 𝒰 ι A) : A ∈ M.approxClosure 𝒰 ι :=
  ValuedLattice.subset_valClosure _ h
theorem range_inclusion_eq_approxClosure : Set.range ((M.closureInclusion 𝒰).app ι) = M.approxClosure 𝒰 ι := (isClosedFamily_approxClosure M 𝒰).range_projection_eq
private theorem exists_preimage_generator :
    ∀ U ∈ 𝒰, ∃ V ∈ (M.closureInclusion 𝒰).app Unit ⁻¹' 𝒰, (M.closureInclusion 𝒰).app Unit V = U := fun _ hU =>
  let ⟨V, hV⟩ := range_inclusion_eq_approxClosure.symm.subset (generated_mem_approxClosure (.gen hU))
  ⟨V, show _ ∈ 𝒰 from hV ▸ hU, hV⟩
theorem approxClosure_preimage_eq_univ : (M.gen 𝒰).approxClosure ((M.closureInclusion 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ := by
  refine Set.eq_univ_of_forall fun A ε hε => ?_
  obtain ⟨B, hB, hd⟩ := range_inclusion_eq_approxClosure.subset ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := (M.closureInclusion 𝒰).exists_generated_preimage exists_preimage_generator hB
  exact ⟨B', hB', by rwa [← closureInclusion_preserves.dist2]⟩
theorem approxClosure.closure_subset2 : ValuedLattice.valClosure (M.approxClosure 𝒰 ι) ⊆ M.approxClosure 𝒰 ι := (ValuedLattice.valClosure_idem _).subset

theorem approxClosure.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.approxClosure 𝒱 Unit) : M.approxClosure 𝒰 ι ⊆ M.approxClosure 𝒱 ι :=
  fun _ hA => approxClosure.closure_subset2 fun ε hε =>
    let ⟨B, hB, hd⟩ := hA ε hε; ⟨B, (isClosedFamily_approxClosure M 𝒱).mem_of_generated h hB, hd⟩
theorem approxClosure.map_mem2 {N : FiniteRankModel.{u} R} {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ : PreservesDim φ)
    {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.approxClosure 𝒱 Unit) {A : M.Sub ι}
    (hA : A ∈ M.approxClosure 𝒰 ι) : φ.app ι A ∈ N.approxClosure 𝒱 ι := by
  refine approxClosure.closure_subset2 fun ε hε => ?_
  obtain ⟨B, hB, hd⟩ := hA ε hε
  exact ⟨_, (isClosedFamily_approxClosure N 𝒱).mem_of_generated (Set.image_subset_iff.2 h)
    (φ.generated_app (𝒱 := φ.app Unit '' 𝒰) (fun U hU => .gen ⟨U, hU, rfl⟩) hB), by rwa [hφ.dist2]⟩
theorem approxClosure.eq_on_approxClosure {N : FiniteRankModel.{u} R} {φ ψ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ : PreservesDim φ) (hψ : PreservesDim ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.approxClosure 𝒰 ι) :
    φ.app ι A = ψ.app ι A := by
  refine ValuedLattice.eq_of_valDist_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (ValuedLattice.valDist_nonneg _ _))
  obtain ⟨B, hB, hd⟩ := hA (ε / 2) (half_pos hε)
  have := ValuedLattice.valDist_triangle (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.dist2, φ.app_eq_of_eq_on_generators h hB, hψ.dist2, ValuedLattice.valDist_comm B A] at this
  linarith
theorem range_filtrationMap_eq :
    Set.range (mapFiltration (M.closureInclusion 𝒰) (closureInclusion_preserves Unit)) = {y | ∀ a, y.step a ∈ M.approxClosure 𝒰 Unit} := by
  have hk : PreservesDim (M.closureInclusion 𝒰) := closureInclusion_preserves
  ext y
  refine ⟨by rintro ⟨x, rfl⟩ a; exact range_inclusion_eq_approxClosure.subset ⟨_, rfl⟩, fun hy => ?_⟩
  let s : ℝ → (M.gen 𝒰).Sub Unit := fun a =>
    ⟨(y.step a).1, (SubmoduleModel.IsClosedFamily.mem_subsystem_iff (C := fun ι _ => M.approxClosure 𝒰 ι) (y.step a)).2 (hy a)⟩
  have hValEqStep : ∀ a, val (s a) = val (y.step a) := fun a => by
    rw [val_eq_dim, val_eq_dim, ← hk Unit (s a)]; rfl
  refine ⟨Filtration2.of_dist_le2 s
    { anti := fun a b hab => hk.app_le_app_iff.1 (y.anti hab)
      left := fun a => hk.injective_apply_zero (by simp only [hk.app_iInf]; exact y.left a)
      top := hk.injective_apply_zero (by rw [hk.app_iSup, SubmoduleModel.Hom.app_top]; exact y.top)
      bot := hk.injective_apply_zero (by rw [hk.app_iInf, SubmoduleModel.Hom.app_bot]; exact y.bot)
      stepCondition2 := by simpa only [hValEqStep] using y.stepCondition2
      massCondition := by simpa only [hValEqStep, lattice_unitDim_eq, hk.mass2] using y.massCondition }, rfl⟩
theorem GroupAction2.exists_restricted_action {G : Type} [Group G] (a : GroupAction2 G M)
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.approxClosure 𝒰 Unit) :
    ∃ b : GroupAction2 G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.closureInclusion 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.closureInclusion 𝒰).app ι A) := by
  have hk : PreservesDim (M.closureInclusion 𝒰) := closureInclusion_preserves
  let φ : G → (M.gen 𝒰).toSubmoduleModel.Hom (M.gen 𝒰).toSubmoduleModel := fun g =>
    (isClosedFamily_approxClosure M 𝒰).lift ((a.hom g).comp (M.closureInclusion 𝒰)) fun ι _ A =>
      approxClosure.map_mem2 (a.hom_preserves_rank g) (h g) (range_inclusion_eq_approxClosure.subset ⟨A, rfl⟩)
  have hφ : ∀ g ι [Fintype ι] A,
      (M.closureInclusion 𝒰).app ι ((φ g).app ι A) = (a.hom g).app ι ((M.closureInclusion 𝒰).app ι A) :=
    fun _ _ _ _ => rfl
  exact ⟨⟨⟨φ, fun ι _ A => hk.injective_apply_zero (by rw [hφ, a.one]),
    fun g g' ι _ A => hk.injective_apply_zero (by rw [hφ, a.mul, hφ, hφ])⟩,
    fun g ι _ A => by rw [← hk ι ((φ g).app ι A), hφ, a.size2, hk]⟩, hφ⟩
end Gen
theorem exists_hom_preservesDim {T : Type} (M N : FiniteRankModel.{u} R) (U : Option T → M.Sub Unit)
    (V : Option T → N.Sub Unit) (hU : U none = ⊤) (hV : V none = ⊤)
    (hgen : ∀ (ι : Type) [Fintype ι], M.approxClosure (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (U (a i))) =
      size2 (M := N) (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (V (a i)))) :
    ∃ φ : M.toSubmoduleModel.Hom N.toSubmoduleModel, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), size2 (M := N) (φ.app ι A) = size2 A :=
  exists_hom_of_dense_generators hU hV h hgen
theorem hom_ext_of_generates {M N : FiniteRankModel.{u} R} {𝒰 : Set (M.Sub Unit)}
    (hgen : ∀ (ι : Type) [Fintype ι], M.approxClosure 𝒰 ι = Set.univ)
    {φ ψ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ : PreservesDim φ) (hψ : PreservesDim ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) : φ = ψ :=
  SubmoduleModel.Hom.ext fun ι _ A => approxClosure.eq_on_approxClosure hφ hψ h (by rw [hgen]; exact Set.mem_univ A)
theorem exists_lifted_group_action {T G : Type} [Group G] [MulAction G T] (M : FiniteRankModel.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.approxClosure (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) ((a i).elim ⊤ U)) =
      size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : GroupAction2 G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have hOptionRangeUniv : ∀ (ι : Type) [Fintype ι],
      M.approxClosure (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.univ_subset_iff.1 <| hgen ι ▸
      approxClosure.mono (by rintro _ ⟨j, rfl⟩; exact generated_mem_approxClosure (.gen ⟨some j, rfl⟩))
  choose φ hPhiOnGenerators hPhiSpec11 using fun g : G =>
    exists_hom_preservesDim M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j)) rfl rfl hOptionRangeUniv
      (h g)
  have hU : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => hPhiOnGenerators g (some j)
  have e1 : φ 1 = SubmoduleModel.Hom.id2 M.toSubmoduleModel := hom_ext_of_generates hgen (hPhiSpec11 1) (PreservesDim.id2 M)
    (by rintro _ ⟨j, rfl⟩; rw [hU, one_smul, SubmoduleModel.Hom.id_app2])
  have em : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    hom_ext_of_generates hgen (hPhiSpec11 _) (PreservesDim.comp (hPhiSpec11 g') (hPhiSpec11 g))
      (by rintro _ ⟨j, rfl⟩; rw [hU, SubmoduleModel.Hom.comp_app2, hU, hU, mul_smul])
  exact ⟨⟨⟨φ, fun ι _ A => by rw [e1, SubmoduleModel.Hom.id_app2], fun g g' ι _ A => by
    rw [em, SubmoduleModel.Hom.comp_app2]⟩, hPhiSpec11⟩, hU⟩
end FiniteRankModel

end AuxiliaryTheory
