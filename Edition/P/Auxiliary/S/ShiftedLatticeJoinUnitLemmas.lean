/- Reading edition
Proves properties of the real shift on lattice subobjects and of joining with a shifted
unit, including additivity, monotonicity, distance invariance, and recovering closed
subobjects from their shifted joins.
-/

module

public import P.Auxiliary.C.ClosedSublatticesAndValuationScalingPart2
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.ClosedSubmoduleTheory
open Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

private theorem shift_zero_eq_self (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])

theorem shift_eq_neg_lattice_shift (t : ℝ) (hS : S ∈ T.L ι) : T.scale2 t S = (T.shift (-t) ι ⟨S, hS⟩).1 :=
  T.tensorPowEqShift t ⟨S, hS⟩
theorem shift_mem_lattice (t : ℝ) (hS : S ∈ T.L ι) : T.scale2 t S ∈ T.L ι :=
  shift_eq_neg_lattice_shift t hS ▸ (T.shift (-t) ι ⟨S, hS⟩).2
theorem shift_add4 (s t : ℝ) (hS : S ∈ T.L ι) : T.scale2 (s + t) S = T.scale2 s (T.scale2 t S) := by
  rw [shift_eq_neg_lattice_shift _ hS, shift_eq_neg_lattice_shift s (shift_mem_lattice t hS), neg_add, T.shift_add]
  congr 2; exact Subtype.ext (shift_eq_neg_lattice_shift t hS).symm
theorem shift_zero3 (hS : S ∈ T.L ι) : T.scale2 0 S = S := by
  rw [shift_eq_neg_lattice_shift 0 hS, neg_zero]; exact congrArg Subtype.val (shift_zero_eq_self ⟨S, hS⟩)
theorem shift_mono3 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') :
    T.scale2 t S ≤ T.scale2 t S' := by
  rw [shift_eq_neg_lattice_shift t hS, shift_eq_neg_lattice_shift t hS']
  exact (T.shift (-t) ι).monotone (show (⟨S, hS⟩ : T.L ι) ≤ ⟨S', hS'⟩ from h)
theorem rel_shift_shift3 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.rel (T.scale2 t S) (T.scale2 t S') = T.rel S S' := by
  rw [shift_eq_neg_lattice_shift t hS, shift_eq_neg_lattice_shift t hS']; exact T.shift5 _ _ _ _
theorem shift_map_sup (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.scale2 t (S.map g ⊔ B) = (T.scale2 t S).map g ⊔ T.scale2 t B := by
  rw [shift_eq_neg_lattice_shift t (T.map3 g S hS B hB), shift_eq_neg_lattice_shift t hS, shift_eq_neg_lattice_shift t hB]
  exact T.shift_mul (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem shifted_unit_mem (φ : ℝ) : T.scale2 φ (T.o.pow ι) ∈ T.L ι :=
  shift_mem_lattice φ (T.base_mem_closed ι)
theorem shift_shift_unit (t φ : ℝ) : T.scale2 t (T.scale2 (φ - t) (T.o.pow ι)) = T.scale2 φ (T.o.pow ι) := by
  rw [← shift_add4 _ _ (T.base_mem_closed ι), add_sub_cancel]
theorem shifted_unit_antitone {φ φ' : ℝ} (h : φ ≤ φ') : T.scale2 φ' (T.o.pow ι) ≤ T.scale2 φ (T.o.pow ι) := by
  rw [← shift_shift_unit φ φ']
  exact shift_mono3 φ (shifted_unit_mem _) (T.base_mem_closed ι) (T.pow_le_pow_of_le _ (sub_nonneg.2 h) _ (T.closure3 ι (T.base_mem_closed ι)))
theorem map_shifted_unit_le (φ : ℝ) (g : Matrix κ ι ℤ) :
    (T.scale2 φ (T.o.pow ι)).map g ≤ T.scale2 φ (T.o.pow κ) := by
  simpa [sup_eq_right.2 (SubmoduleModel.Sub.map_pow_le g T.o)] using
    (shift_map_sup φ g (T.base_mem_closed ι) (T.base_mem_closed κ)).ge

theorem lowSup_mem (φ : ℝ) (hS : S ∈ T.C ι) : T.joinShiftedUnit φ S ∈ T.L ι :=
  T.supShiftedOriginMem φ S hS
theorem height_le_append_identity (φ : ℝ) (S : T.Sub ι) : S ≤ T.joinShiftedUnit φ S :=
  le_sup_left
theorem shifted_unit_le_joinShiftedUnit (φ : ℝ) (S : T.Sub ι) : T.scale2 φ (T.o.pow ι) ≤ T.joinShiftedUnit φ S :=
  le_sup_right
theorem joinShiftedUnit_mono (φ : ℝ) (h : S ≤ S') : T.joinShiftedUnit φ S ≤ T.joinShiftedUnit φ S' :=
  sup_le_sup_right h _
theorem joinShiftedUnit_antitone {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.joinShiftedUnit φ' S ≤ T.joinShiftedUnit φ S :=
  sup_le_sup_left (shifted_unit_antitone h) S
theorem joinShiftedUnit_absorb {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.joinShiftedUnit φ (T.joinShiftedUnit φ' S) = T.joinShiftedUnit φ S := by
  simp only [Closed2.joinShiftedUnit, sup_assoc, sup_eq_right.2 (shifted_unit_antitone h)]
theorem joinShiftedUnit_tensorPow (t φ : ℝ) (hS : S ∈ T.C ι) : T.joinShiftedUnit φ (T.scale2 t S) = T.scale2 t (T.joinShiftedUnit (φ - t) S) :=
  T.tensorPow_limit_sup_shiftedBase t φ S hS
theorem joinShiftedUnit_map (φ : ℝ) (g : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.joinShiftedUnit φ (S.map g) = (T.joinShiftedUnit φ S).map g ⊔ T.scale2 φ (T.o.pow κ) := by
  simp only [Closed2.joinShiftedUnit, SubmoduleModel.Sub.map_sup2, sup_assoc, sup_eq_right.2 (map_shifted_unit_le φ g)]
theorem rel_eq_iSup_join_shifted_unit (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.joinShiftedUnit n S) (T.joinShiftedUnit n S') := by
  rw [T.rel_span_sup_level_pow S hS S' hS']
  exact iSup_congr fun n => by
    rw [Closed2.joinShiftedUnit, Closed2.joinShiftedUnit, ← T.rel_sup_left (S ⊔ _), sup_sup_sup_comm, sup_idem]
theorem rel_joinShiftedUnit_mono (S S' : T.Sub ι) :
    Monotone fun φ : ℝ => T.rel (T.joinShiftedUnit φ S) (T.joinShiftedUnit φ S') := fun φ φ' h => by
  dsimp only; rw [← joinShiftedUnit_absorb h S, ← joinShiftedUnit_absorb h S']; exact T.rel_sup_le _ _ _
theorem le_of_le_joinShiftedUnit (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.joinShiftedUnit n S') : S ≤ S' :=
  T.strict <| (rel_eq_iSup_join_shifted_unit hS hS').trans <|
    ENNReal.iSup_eq_zero.2 fun n => T.rel_eq_zero_of_le (sup_le (h n) (shifted_unit_le_joinShiftedUnit _ _))
theorem eq_of_joinShiftedUnit_eq (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.joinShiftedUnit φ S = T.joinShiftedUnit φ S') :
    S = S' :=
  le_antisymm (le_of_le_joinShiftedUnit hS hS' fun n => h n ▸ height_le_append_identity _ _)
    (le_of_le_joinShiftedUnit hS' hS fun n => h n ▸ height_le_append_identity _ _)
end AuxiliaryTheory.ClosedSubmoduleTheory
