/- Reading edition
Constructs the power of a submodule system by flattening product indices, transfers maps,
comaps and relative measures along this flattening, and embeds the original system by
replication.
-/

module

public import P.Auxiliary.D.DimensionTheoryConstructions
public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
def powerMatrix (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

def uncurrySubmodule : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm

theorem mem_uncurry_submodule {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ uncurrySubmodule A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

variable [Fintype ι] [Fintype κ]

theorem arithmetic_action_power_matrix (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => act2 W (powerMatrix κ t) x (j, k)) = act2 (κ → W) t fun i k => x (i, k) := by
  funext j k
  classical
  simp [arithmeticAction_apply, powerMatrix, Finset.sum_apply, Fintype.sum_prod_type, ite_smul]

theorem uncurry_submodule_comap (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    uncurrySubmodule (B.comap (act2 (κ → W) t)) = (uncurrySubmodule B).comap (act2 W (powerMatrix κ t)) := by
  ext x
  simp only [mem_uncurry_submodule, Submodule.mem_comap, arithmetic_action_power_matrix]

theorem uncurry_submodule_map (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    uncurrySubmodule (A.map (act2 (κ → W) t)) = (uncurrySubmodule A).map (act2 W (powerMatrix κ t)) := by
  ext x
  simp only [mem_uncurry_submodule, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨fun p => y p.1 p.2, hy, funext fun (j, k) =>
      congrFun (congrFun ((arithmetic_action_power_matrix t fun p => y p.1 p.2).trans hyx) j) k⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, (arithmetic_action_power_matrix t z).symm⟩
end Module

namespace SubmoduleModel
variable (M : SubmoduleModel.{u} R) (κ : Type) [Fintype κ]

theorem is_submodule_system_power : IsSubmoduleSystem R (κ → M.W) fun ι => {A | uncurrySubmodule A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by simpa using M.bot_mem _
  inf_mem hA hB := by simpa using M.inf_mem hA hB
  sup_mem hA hB := by simpa using M.sup_mem hA hB
  map_mem t _ hA := by simpa [uncurry_submodule_map] using M.map_mem _ hA
  closedUnderReindexing t _ hB := by simpa [uncurry_submodule_comap] using M.closedUnderReindexing _ hB

def power2 : SubmoduleModel.{u} R := of_dist_le2 (κ → M.W) (fun ι => {A | uncurrySubmodule A ∈ M.D (ι × κ)}) (is_submodule_system_power M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.power2 κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨uncurrySubmodule (W := M.W) A.1, A.2⟩
  invFun B := ⟨(uncurrySubmodule (W := M.W)).symm B.1,
    (congrArg (· ∈ M.D _) (uncurrySubmodule.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext (uncurrySubmodule.symm_apply_apply A.1)
  right_inv B := Subtype.ext (uncurrySubmodule.apply_symm_apply B.1)
  map_rel_iff' := uncurrySubmodule.le_iff_le

theorem mem_flat {A : (M.power2 κ).Sub ι} {x : ι × κ → M.W} :
    x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 := Iff.rfl

theorem mem_flat_symm {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.power2 κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  simpa using (mem_flat (A := flat.symm B) (x := fun p : ι × κ => x p.1 p.2)).symm

theorem flat_map (t : Matrix ι' ι R) (A : (M.power2 κ).Sub ι) :
    flat (A.map t) = (flat A).map (powerMatrix κ t) :=
  Subtype.ext (uncurry_submodule_map t A.1)

theorem flat_comap (t : Matrix ι' ι R) (B : (M.power2 κ).Sub ι') :
    flat (B.comap2 t) = (flat B).comap2 (powerMatrix κ t) :=
  Subtype.ext (uncurry_submodule_comap t B.1)

def replicateSub (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.power2 κ).Sub ι :=
  flat.symm (Sub.stack fun _ : κ => A)

theorem flat_replicate_sub (A : M.Sub ι) : flat (replicateSub κ A) = Sub.stack fun _ : κ => A :=
  flat.apply_symm_apply _

theorem mem_replicate_sub {A : M.Sub ι} {x : ι → κ → M.W} :
    x ∈ (replicateSub κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 := by
  rw [replicateSub, mem_flat_symm, Sub.mem_pi2]

omit [Fintype κ] [Fintype ι'] in
theorem arithmetic_action_apply_coord (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => act2 (κ → M.W) t x j k) = act2 M.W t fun i => x i k := by
  funext j
  simp only [arithmeticAction_apply, Finset.sum_apply, Pi.smul_apply]

theorem replicate_sub_comap (t : Matrix ι' ι R) (B : M.Sub ι') :
    replicateSub κ (B.comap2 t) = (replicateSub κ B).comap2 t := by
  ext x
  exact mem_replicate_sub.trans ((Sub.mem_comap2.trans mem_replicate_sub).trans (forall_congr' fun k =>
    (congrArg (· ∈ B.1) (arithmetic_action_apply_coord t x k)).to_iff.trans Sub.mem_comap2.symm)).symm

theorem replicate_sub_map (t : Matrix ι' ι R) (A : M.Sub ι) :
    replicateSub κ (A.map t) = (replicateSub κ A).map t := by
  refine Sub.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
  · choose y hy hyx using fun k => Sub.mem_map2.mp (mem_replicate_sub.mp h k)
    refine Sub.mem_map2.mpr ⟨fun i k => y k i, mem_replicate_sub.mpr hy, ?_⟩
    exact funext fun j => funext fun k =>
      (congrFun (arithmetic_action_apply_coord t (fun i k => y k i) k) j).trans (congrFun (hyx k) j)
  · obtain ⟨z, hz, rfl⟩ := Sub.mem_map2.mp h
    exact mem_replicate_sub.mpr fun k =>
      Sub.mem_map2.mpr ⟨_, mem_replicate_sub.mp hz k, (arithmetic_action_apply_coord t z k).symm⟩

def replicateHom (M : SubmoduleModel.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.power2 κ) where
  app _ _ :=
    { toFun := replicateSub κ
      map_sup' A B := flat.injective <| by simp [flat_replicate_sub, Sub.pi_sup]
      map_inf' A B := flat.injective <| by simp [flat_replicate_sub, Sub.pi_inf]
      map_top' := flat.injective <| by simp [flat_replicate_sub]
      map_bot' := flat.injective <| by simp [flat_replicate_sub] }
  mapComm := replicate_sub_map
  comapComm := replicate_sub_comap
end SubmoduleModel

namespace FiniteRankModel
variable (M : FiniteRankModel.{u} R) (κ : Type) [Fintype κ]
open SubmoduleModel

theorem is_measured_system_power : IsMeasuredSystem (M.toSubmoduleModel.power2 κ) fun A B => M.rel (flat A) (flat B) where
  rel_eq_zero_of_le h := M.rel_eq_zero_of_le (flat.monotone h)
  rel_refl A B := by simpa using M.rel_refl (flat A) (flat B)
  rel_add hCB hBA := M.rel_add (flat.monotone hCB) (flat.monotone hBA)
  rel_map t A B := by simpa [flat_map, flat_comap] using M.rel_map (powerMatrix κ t) (flat A) (flat B)

theorem is_strict_complete_finite_power :
    IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 (M.toSubmoduleModel.power2 κ) (fun A B => M.rel (flat A) (flat B))
      (is_measured_system_power M κ)) where
  strict h := flat.le_iff_le.mp (M.strict h)
  complete :=
    { up := fun A hA h => by
        obtain ⟨B, h1, h2⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩
      down := fun A hA h => by
        obtain ⟨B, h1, h2⟩ :=
          M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩ }
  fin := FiniteRankModel.rel_ne_top _ _

def power2 : FiniteRankModel.{u} R :=
  FiniteRankModel.of_dist_le2 (MeasuredSystem.of_dist_le2 (M.toSubmoduleModel.power2 κ) (fun A B => M.rel (flat A) (flat B)) (is_measured_system_power M κ))
    (is_strict_complete_finite_power M κ)

variable {M κ} [Fintype ι]

theorem dimension_power_eq_flat (A : (M.toSubmoduleModel.power2 κ).Sub ι) : size2 (M := M.power2 κ) A = size2 (M := M) (flat A) :=
  congrArg (fun B => (M.rel (flat A) B).toReal) flat.map_bot
end FiniteRankModel
end AuxiliaryTheory
