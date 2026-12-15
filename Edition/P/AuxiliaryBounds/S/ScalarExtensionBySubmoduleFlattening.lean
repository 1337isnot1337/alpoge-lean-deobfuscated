/- Reading edition
Constructs a submodule system over an extension field and proves that flattening preserves
lattice operations and matrix actions and recovers precisely the scalar-stable submodules.
-/

module
public import P.AuxiliaryBounds.R.RestrictionOfScalarsAndFlattening

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace ScalarExtension4

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable {W : Type} [AddCommGroup W] [Module ℚ W]

variable (A : ArithmeticModel)

def weightLevelSet (κ : Type) : Set (Submodule L (κ → ScalarExtensionSpace b A.M.W)) := {S | restrictScalarsImage b S ∈ A.M.D (κ × D)}

theorem extended_submodules_closed : IsSubmoduleSystem L (ScalarExtensionSpace b A.M.W) (weightLevelSet b A) where
  bot_mem κ _ := by
    show restrictScalarsImage b ⊥ ∈ A.M.D (κ × D)
    rw [restrict_scalars_image_bot]; exact A.M.bot_mem _
  inf_mem := by
    intro κ _ S T hS hT
    show restrictScalarsImage b (S ⊓ T) ∈ A.M.D (κ × D)
    rw [restrict_scalars_image_inf]; exact A.M.inf_mem hS hT
  sup_mem := by
    intro κ _ S T hS hT
    show restrictScalarsImage b (S ⊔ T) ∈ A.M.D (κ × D)
    rw [restrict_scalars_image_sup]; exact A.M.sup_mem hS hT
  map_mem := by
    intro κ κ' _ _ t S hS
    show restrictScalarsImage b (S.map (act2 (ScalarExtensionSpace b A.M.W) t)) ∈ A.M.D (κ' × D)
    rw [restrict_scalars_image_map]; exact A.M.map_mem _ hS
  closedUnderReindexing := by
    intro κ κ' _ _ t S hS
    show restrictScalarsImage b (S.comap (act2 (ScalarExtensionSpace b A.M.W) t)) ∈ A.M.D (κ × D)
    rw [restrict_scalars_image_comap]; exact A.M.closedUnderReindexing _ hS

def scalarExtensionSystem : SubmoduleModel.{0} L := SubmoduleModel.of_dist_le2 (ScalarExtensionSpace b A.M.W) (weightLevelSet b A) (extended_submodules_closed b A)

def flatten3 {κ : Type} (S : (scalarExtensionSystem b A).Sub κ) : A.M.Sub (κ × D) := ⟨restrictScalarsImage b S.1, S.2⟩

variable {b A}

theorem flatten_le_iff {κ : Type} [Fintype κ] {S T : (scalarExtensionSystem b A).Sub κ} : flatten3 b A S ≤ flatten3 b A T ↔ S ≤ T :=
  restrict_scalars_image_le_iff b

theorem flatten_injective {κ : Type} [Fintype κ] : Function.Injective (flatten3 b A (κ := κ)) := fun _ _ h =>
  le_antisymm (flatten_le_iff.1 h.le) (flatten_le_iff.1 h.ge)

theorem flatten_inf {κ : Type} [Fintype κ] (S T : (scalarExtensionSystem b A).Sub κ) :
    flatten3 b A (S ⊓ T) = flatten3 b A S ⊓ flatten3 b A T := Subtype.ext (restrict_scalars_image_inf b S.1 T.1)

theorem flatten_sup2 {κ : Type} [Fintype κ] (S T : (scalarExtensionSystem b A).Sub κ) :
    flatten3 b A (S ⊔ T) = flatten3 b A S ⊔ flatten3 b A T := Subtype.ext (restrict_scalars_image_sup b S.1 T.1)

theorem flatten_bot {κ : Type} [Fintype κ] : flatten3 b A (⊥ : (scalarExtensionSystem b A).Sub κ) = ⊥ :=
  Subtype.ext (restrict_scalars_image_bot b)

theorem flatten_top {κ : Type} [Fintype κ] : flatten3 b A (⊤ : (scalarExtensionSystem b A).Sub κ) = ⊤ :=
  Subtype.ext (restrict_scalars_image_top b)

theorem flatten_map {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (scalarExtensionSystem b A).Sub κ) :
    flatten3 b A (S.map t) = (flatten3 b A S).map (reg2 b t) := Subtype.ext (restrict_scalars_image_map b t S.1)

theorem flatten_comap {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (scalarExtensionSystem b A).Sub κ') :
    flatten3 b A (S.comap2 t) = (flatten3 b A S).comap2 (reg2 b t) := Subtype.ext (restrict_scalars_image_comap b t S.1)

theorem submodule_map_scalar_le {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : Submodule L (κ → ScalarExtensionSpace b W)) :
    S.map (act2 (ScalarExtensionSpace b W) (a • (1 : Matrix κ κ L))) ≤ S := by
  rintro y ⟨x, hx, rfl⟩
  rw [arithmeticAction_scalar_matrix]
  exact S.smul_mem a hx

theorem map_smul_one_le3 {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : (scalarExtensionSystem b A).Sub κ) :
    S.map (a • (1 : Matrix κ κ L)) ≤ S :=
  submodule_map_scalar_le a S.1

theorem flatten_scalar_stable {κ : Type} [Fintype κ] [DecidableEq κ] (S : (scalarExtensionSystem b A).Sub κ) :
    BoundedTensorSublattice b A (flatten3 b A S) := fun a => by
  rw [← flatten_map]
  exact flatten_le_iff.2 (map_smul_one_le3 a S)

theorem scalar_stable_map_le {κ : Type} [Fintype κ] [DecidableEq κ] {S : A.M.Sub (κ × D)} (h : BoundedTensorSublattice b A S) (a : L) :
    (S.1 : Submodule ℚ (κ × D → A.M.W)).map (act2 A.M.W (reg2 b (a • (1 : Matrix κ κ L)))) ≤ S.1 :=
  h a

def unflatten3 {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : BoundedTensorSublattice b A S) :
    (scalarExtensionSystem b A).Sub κ :=
  ⟨unflattenSubmodule b (S.1 : Submodule ℚ (κ × D → A.M.W)) (scalar_stable_map_le h),
    (congrArg (· ∈ A.M.D (κ × D)) (flatten_unflatten_submodule b (S.1 : Submodule ℚ (κ × D → A.M.W)) (scalar_stable_map_le h))).mpr
      S.2⟩

theorem flatten_unflatten {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : BoundedTensorSublattice b A S) :
    flatten3 b A (unflatten3 S h) = S :=
  Subtype.ext (flatten_unflatten_submodule b (S.1 : Submodule ℚ (κ × D → A.M.W)) (scalar_stable_map_le h))

variable (b A)

end ScalarExtension4

end ZeroEstimates.Field
