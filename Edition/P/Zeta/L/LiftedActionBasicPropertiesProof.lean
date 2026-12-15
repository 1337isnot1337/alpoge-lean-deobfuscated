/- Reading edition
Expresses lifted generator actions as linear combinations, reduces them to the residue
field where they are injective, and deduces they preserve primitivity, zero coordinates
and scalar multiplication.
-/

module

public import P.Zeta.S.SwapRenamingOrbitInterfaces
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace LiftedGeneratorActionLaws
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem lifted_action_eq_linear_combination (g : LinearGroup p m) (v : WittCoordinateVector p) :
    liftedGeneratorAction g v = Finsupp.linearCombination (WittRing2 p) (fun l => liftLevelVector (g.1 (basisVector l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem lifted_action_apply_eq_zero_of_support (g : LinearGroup p m) (v : WittCoordinateVector p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (basisVector l) i = 0) : liftedGeneratorAction g v i = 0 := by
  unfold liftedGeneratorAction
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [liftLevelVector, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem apply_zero_eq_zero_of_mem_hyp {a : LevelVector p m} (ha : a ∈ CoordinateModels.hyp (1 : LinearGroup p m) 0) : a 0 = 0 := by
  have hle : CoordinateModels.hyp (1 : LinearGroup p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def levelResidueHom (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PrimeFieldClosure p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PrimeFieldClosure p)

def reduceWittCoordinates : WittCoordinateVector p →+ (ℕ →₀ PrimeFieldClosure p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)).toAddMonoidHom

def reduce (g : LinearGroup p m) : (ℕ →₀ PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (ℕ →₀ PrimeFieldClosure p) :=
  Finsupp.linearCombination (PrimeFieldClosure p) fun l => (g.1 (basisVector l)).mapRange (levelResidueHom p m) (map_zero _)

theorem constant_coeff_cast_val_eq_level_residue (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : WittRing2 p)) = levelResidueHom p m x := by
  rw [map_natCast, levelResidueHom, ZMod.castHom_apply, ZMod.natCast_val]

theorem reduce_witt_coordinates_smul_lift (x : WittRing2 p) (a : LevelVector p m) :
    reduceWittCoordinates (x • liftLevelVector a) = WittVector.constantCoeff x • a.mapRange (levelResidueHom p m) (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : WittRing2 p)) = WittVector.constantCoeff x * levelResidueHom p m (a i)
  rw [map_mul, constant_coeff_cast_val_eq_level_residue]

theorem reduce_witt_coordinates_lifted_action (g : LinearGroup p m) (v : WittCoordinateVector p) : reduceWittCoordinates (liftedGeneratorAction g v) = reduce g (reduceWittCoordinates v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [lifted_action_eq_linear_combination]
  | add v w hWitness hw =>
    rw [lifted_action_eq_linear_combination, map_add, ← lifted_action_eq_linear_combination,
      ← lifted_action_eq_linear_combination, map_add, hWitness, hw, map_add, map_add]
  | single l x =>
    rw [liftedGeneratorAction, Finsupp.sum_single_index (by rw [zero_smul]), reduce_witt_coordinates_smul_lift]
    simp [reduceWittCoordinates, reduce, Finsupp.linearCombination_single]

theorem reduce_map_range_level_residue_hom (g : LinearGroup p m) (a : LevelVector p m) :
    reduce g (a.mapRange (levelResidueHom p m) (map_zero _)) = (g.1 a).mapRange (levelResidueHom p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have hSingle : (Finsupp.single l r : LevelVector p m) = r • basisVector l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, hSingle, map_smul]
    ext i
    simp

theorem reduce_injective (g : LinearGroup p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have hInvApply : (g⁻¹).1 (g.1 (basisVector l)) = basisVector l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have hSingle : reduce g (Finsupp.single l b) = b • (g.1 (basisVector l)).mapRange (levelResidueHom p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, hSingle, map_smul, reduce_map_range_level_residue_hom, hInvApply, Finsupp.mapRange_single, map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem is_unit_iff_constant_coeff_ne_zero (x : WittRing2 p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x (by simpa using h)⟩

theorem is_primitive_lifted_generator_action3 (g : LinearGroup p m) {v : WittCoordinateVector p} (hWitness : v.IsPrimitive3) : (liftedGeneratorAction g v).IsPrimitive3 := by
  obtain ⟨l, hl⟩ := hWitness
  have hNonzero : reduceWittCoordinates v ≠ 0 := fun h =>
    (is_unit_iff_constant_coeff_ne_zero _).1 hl (by simpa [reduceWittCoordinates] using DFunLike.congr_fun h l)
  have hne' : reduceWittCoordinates (liftedGeneratorAction g v) ≠ 0 := by
    rw [reduce_witt_coordinates_lifted_action]
    exact fun h => hNonzero (reduce_injective g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (is_unit_iff_constant_coeff_ne_zero _).2 (by simpa [reduceWittCoordinates] using hi)⟩

end LiftedGeneratorActionLaws

open LiftedGeneratorActionLaws in
theorem lifted_generator_action_laws : LiftedGeneratorActionLaws := by
  intro p _ m g v i hDim _ hVecProp hWitness
  refine ⟨lifted_action_apply_eq_zero_of_support g v 0 fun l hl => ?_, is_primitive_lifted_generator_action3 g hWitness,
    lifted_action_apply_eq_zero_of_support g v i, fun c => ?_⟩
  · have hlNeZero : l ≠ 0 := by
      rintro rfl
      exact hl hDim
    have hmem : basisVector l ∈ CoordinateModels.hyp (1 : LinearGroup p m) 0 := Submodule.subset_span ⟨l, hlNeZero, rfl⟩
    refine apply_zero_eq_zero_of_mem_hyp ?_
    rw [← hVecProp]
    exact Submodule.mem_map_of_mem hmem
  · simp only [lifted_action_eq_linear_combination, map_smul]

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
