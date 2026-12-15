/- Reading edition
Constructs a field action using multiplication matrices and proves that flattening
preserves submodule lattice operations, images and preimages, recovering submodules stable
under scalar matrices.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldExtensionLatticeData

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

def matrixActionHom (W : Type) [AddCommGroup W] [Module ℚ W] : Matrix D D ℚ →ₐ[ℚ] Module.End ℚ (D → W) where
  toFun t := act2 W t
  map_one' := arithmeticAction_one
  map_mul' s t := arithmeticAction_mul s t
  map_zero' := arithmeticAction_zero
  map_add' s t := arithmeticAction_add s t
  commutes' r := by
    show act2 W (algebraMap ℚ (Matrix D D ℚ) r) = algebraMap ℚ (Module.End ℚ (D → W)) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, arithmeticAction_smul, arithmeticAction_one]
    rfl

def ScalarExtensionSpace (_b : Module.Basis D ℚ L) (W : Type) : Type := D → W

variable (W : Type) [AddCommGroup W] [Module ℚ W]

instance : AddCommGroup (ScalarExtensionSpace b W) := inferInstanceAs (AddCommGroup (D → W))

instance : Module ℚ (ScalarExtensionSpace b W) := inferInstanceAs (Module ℚ (D → W))

def leftMulActionHom : L →+* Module.End ℚ (ScalarExtensionSpace b W) :=
  ((matrixActionHom (D := D) W).comp (Algebra.leftMulMatrix b)).toRingHom

instance : Module L (ScalarExtensionSpace b W) := Module.compHom (ScalarExtensionSpace b W) (leftMulActionHom b W)

variable {W}

theorem smul_eq_actOn (a : L) (y : ScalarExtensionSpace b W) :
    a • y = (act2 W (Algebra.leftMulMatrix b a) (y : D → W) : D → W) := rfl

instance : IsScalarTower ℚ L (ScalarExtensionSpace b W) where
  smul_assoc q a y := by
    show act2 W (Algebra.leftMulMatrix b (q • a)) (y : D → W) = q • act2 W (Algebra.leftMulMatrix b a) y
    rw [map_smul]
    exact arithmeticAction_smul_apply (W := W) q _ (y : D → W)

variable (W) in
def uncurryLinearEquiv2 (κ : Type) : (κ → ScalarExtensionSpace b W) ≃ₗ[ℚ] (κ × D → W) where
  toFun x p := (x p.1 : D → W) p.2
  invFun y k := (fun c => y (k, c) : D → W)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem flattenEquiv_apply {κ : Type} (x : κ → ScalarExtensionSpace b W) (k : κ) (c : D) :
    uncurryLinearEquiv2 b W κ x (k, c) = (x k : D → W) c := rfl

theorem sum_apply_coordinate {ι : Type} (s : Finset ι) (f : ι → ScalarExtensionSpace b W) (c : D) :
    ((∑ i ∈ s, f i : ScalarExtensionSpace b W) : D → W) c = ∑ i ∈ s, (f i : D → W) c :=
  Finset.sum_apply c s f

theorem uncurry_arithmetic_action {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (x : κ → ScalarExtensionSpace b W) :
    uncurryLinearEquiv2 b W κ' (act2 (ScalarExtensionSpace b W) t x) = act2 W (reg2 b t) (uncurryLinearEquiv2 b W κ x) := by
  funext p
  obtain ⟨k, c⟩ := p
  rw [flattenEquiv_apply, arithmeticAction_apply, arithmeticAction_apply, Fintype.sum_prod_type, sum_apply_coordinate]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (∑ c', Algebra.leftMulMatrix b (t k i) c c' • (x i : D → W) c') = _
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem arithmeticAction_scalar_matrix {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (x : κ → ScalarExtensionSpace b W) :
    act2 (ScalarExtensionSpace b W) (a • (1 : Matrix κ κ L)) x = a • x := by
  rw [arithmeticAction_smul_apply, arithmeticAction_one_apply]

def restrictScalarsImage {κ : Type} (S : Submodule L (κ → ScalarExtensionSpace b W)) : Submodule ℚ (κ × D → W) :=
  (S.restrictScalars ℚ).map (uncurryLinearEquiv2 b W κ : (κ → ScalarExtensionSpace b W) →ₗ[ℚ] (κ × D → W))

theorem mem_restrict_scalars_image_iff {κ : Type} {S : Submodule L (κ → ScalarExtensionSpace b W)} {y : κ × D → W} :
    y ∈ restrictScalarsImage b S ↔ (uncurryLinearEquiv2 b W κ).symm y ∈ S := by
  rw [restrictScalarsImage, Submodule.mem_map_equiv, Submodule.restrictScalars_mem]

theorem restrict_scalars_image_le_iff {κ : Type} {S T : Submodule L (κ → ScalarExtensionSpace b W)} :
    restrictScalarsImage b S ≤ restrictScalarsImage b T ↔ S ≤ T := by
  constructor
  · intro h x hx
    have hy : uncurryLinearEquiv2 b W κ x ∈ restrictScalarsImage b S := by
      rw [mem_restrict_scalars_image_iff, LinearEquiv.symm_apply_apply]; exact hx
    have := h hy
    rwa [mem_restrict_scalars_image_iff, LinearEquiv.symm_apply_apply] at this
  · intro h y hy
    rw [mem_restrict_scalars_image_iff] at hy ⊢
    exact h hy

theorem restrict_scalars_image_inf {κ : Type} (S T : Submodule L (κ → ScalarExtensionSpace b W)) :
    restrictScalarsImage b (S ⊓ T) = restrictScalarsImage b S ⊓ restrictScalarsImage b T := by
  ext y
  simp only [Submodule.mem_inf, mem_restrict_scalars_image_iff]

theorem restrict_scalars_image_sup {κ : Type} (S T : Submodule L (κ → ScalarExtensionSpace b W)) :
    restrictScalarsImage b (S ⊔ T) = restrictScalarsImage b S ⊔ restrictScalarsImage b T := by
  have h : (S ⊔ T).restrictScalars ℚ = S.restrictScalars ℚ ⊔ T.restrictScalars ℚ :=
    map_sup (Submodule.restrictScalarsLatticeHom ℚ L (κ → ScalarExtensionSpace b W)) S T
  rw [restrictScalarsImage, restrictScalarsImage, restrictScalarsImage, h, Submodule.map_sup]

theorem restrict_scalars_image_bot {κ : Type} : restrictScalarsImage b (⊥ : Submodule L (κ → ScalarExtensionSpace b W)) = ⊥ := by
  ext y
  rw [mem_restrict_scalars_image_iff, Submodule.mem_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]

theorem restrict_scalars_image_top {κ : Type} : restrictScalarsImage b (⊤ : Submodule L (κ → ScalarExtensionSpace b W)) = ⊤ := by
  ext y
  simp only [mem_restrict_scalars_image_iff, Submodule.mem_top]

theorem restrict_scalars_image_map {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ → ScalarExtensionSpace b W)) :
    restrictScalarsImage b (S.map (act2 (ScalarExtensionSpace b W) t)) = (restrictScalarsImage b S).map (act2 W (reg2 b t)) := by
  ext y
  rw [mem_restrict_scalars_image_iff, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨uncurryLinearEquiv2 b W κ x, ?_, ?_⟩
    · rw [mem_restrict_scalars_image_iff, LinearEquiv.symm_apply_apply]; exact hx
    · rw [← uncurry_arithmetic_action, hxy, LinearEquiv.apply_symm_apply]
  · rintro ⟨z, hz, hzy⟩
    rw [mem_restrict_scalars_image_iff] at hz
    refine ⟨(uncurryLinearEquiv2 b W κ).symm z, hz, ?_⟩
    rw [← hzy, LinearEquiv.eq_symm_apply, uncurry_arithmetic_action, LinearEquiv.apply_symm_apply]

theorem restrict_scalars_image_comap {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ' → ScalarExtensionSpace b W)) :
    restrictScalarsImage b (S.comap (act2 (ScalarExtensionSpace b W) t)) = (restrictScalarsImage b S).comap (act2 W (reg2 b t)) := by
  ext y
  rw [mem_restrict_scalars_image_iff, Submodule.mem_comap, Submodule.mem_comap, mem_restrict_scalars_image_iff]
  have h : (uncurryLinearEquiv2 b W κ').symm (act2 W (reg2 b t) y) = act2 (ScalarExtensionSpace b W) t ((uncurryLinearEquiv2 b W κ).symm y) := by
    rw [LinearEquiv.symm_apply_eq, uncurry_arithmetic_action, LinearEquiv.apply_symm_apply]
  rw [h]

def unflattenSubmodule {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (act2 W (reg2 b (a • (1 : Matrix κ κ L)))) ≤ S) : Submodule L (κ → ScalarExtensionSpace b W) where
  carrier := {x | uncurryLinearEquiv2 b W κ x ∈ S}
  add_mem' := by
    intro x y hx hy
    show uncurryLinearEquiv2 b W κ (x + y) ∈ S
    rw [map_add]; exact S.add_mem hx hy
  zero_mem' := by
    show uncurryLinearEquiv2 b W κ 0 ∈ S
    rw [map_zero]; exact S.zero_mem
  smul_mem' := by
    intro a x hx
    show uncurryLinearEquiv2 b W κ (a • x) ∈ S
    rw [← arithmeticAction_scalar_matrix, uncurry_arithmetic_action]
    exact h a (Submodule.mem_map_of_mem hx)

theorem flatten_unflatten_submodule {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (act2 W (reg2 b (a • (1 : Matrix κ κ L)))) ≤ S) : restrictScalarsImage b (unflattenSubmodule b S h) = S := by
  ext y
  rw [mem_restrict_scalars_image_iff]
  show uncurryLinearEquiv2 b W κ ((uncurryLinearEquiv2 b W κ).symm y) ∈ S ↔ y ∈ S
  rw [LinearEquiv.apply_symm_apply]

end ScalarExtension4

end ZeroEstimates.Field
