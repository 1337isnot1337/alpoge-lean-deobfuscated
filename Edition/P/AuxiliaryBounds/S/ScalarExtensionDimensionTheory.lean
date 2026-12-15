/- Reading edition
Defines the relation on extended submodule systems by flattening and dividing by the index
cardinality. Proves it is a strict, complete, finite relation. Dimension scales by the
index count, so the resulting theory has unit mass.
-/

module
public import P.AuxiliaryBounds.S.ScalarExtensionBySubmoduleFlattening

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

variable (A : ArithmeticModel)

def rel {κ : Type} [Fintype κ] (S T : (scalarExtensionSystem b A).Sub κ) : ℝ≥0∞ :=
  A.M.rel (flatten3 b A S) (flatten3 b A T) / (Fintype.card D : ℝ≥0∞)

include b in
theorem card_index_ne_zero_ennreal : (Fintype.card D : ℝ≥0∞) ≠ 0 := by
  haveI := b.index_nonempty
  exact_mod_cast Fintype.card_ne_zero

theorem rel_isRelation : IsMeasuredSystem (scalarExtensionSystem b A) (rel b A) where
  rel_eq_zero_of_le h := by
    rw [rel, A.M.rel_eq_zero_of_le (flatten_le_iff.2 h), ENNReal.zero_div]
  rel_refl S T := by
    rw [rel, rel, flatten_inf, A.M.rel_refl]
  rel_add hCB hBA := by
    rw [rel, rel, rel, A.M.rel_add (flatten_le_iff.2 hCB) (flatten_le_iff.2 hBA), ENNReal.add_div]
  rel_map t S T := by
    rw [rel, rel, flatten_sup2, flatten_map, flatten_comap, A.M.rel_map]

def extendedMeasured : MeasuredSystem.{0} L := MeasuredSystem.of_dist_le2 (scalarExtensionSystem b A) (rel b A) (rel_isRelation b A)

variable {b A}

theorem rel_eq_zero_iff {κ : Type} [Fintype κ] {S T : (scalarExtensionSystem b A).Sub κ} :
    rel b A S T = 0 ↔ A.M.rel (flatten3 b A S) (flatten3 b A T) = 0 := by
  rw [rel, ENNReal.div_eq_zero_iff]
  simp [ENNReal.natCast_ne_top]

theorem iSup_rel_ne_top2 {κ : Type} [Fintype κ] (f g : ℕ → (scalarExtensionSystem b A).Sub κ)
    (h : (⨆ n, rel b A (f n) (g n)) ≠ ∞) : (⨆ n, A.M.rel (flatten3 b A (f n)) (flatten3 b A (g n))) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card D)) h) ?_
  refine iSup_le fun n => ?_
  calc A.M.rel (flatten3 b A (f n)) (flatten3 b A (g n))
      = (Fintype.card D : ℝ≥0∞) * rel b A (f n) (g n) := by
        rw [rel, ENNReal.mul_div_cancel (card_index_ne_zero_ennreal b) (ENNReal.natCast_ne_top _)]
    _ ≤ (Fintype.card D : ℝ≥0∞) * ⨆ n, rel b A (f n) (g n) := by
        gcongr
        exact le_iSup (fun n => rel b A (f n) (g n)) n

theorem bounded_tensor_sublattice_of_rel_tendsto {κ : Type} [Fintype κ] [DecidableEq κ] (B : A.M.Sub (κ × D))
    (X : ℕ → (scalarExtensionSystem b A).Sub κ) (u : ℕ → ℝ≥0∞) (hu : Tendsto u atTop (𝓝 0))
    (hle : ∀ n, A.M.rel B (flatten3 b A (X n)) + A.M.rel (flatten3 b A (X n)) B ≤ u n) : BoundedTensorSublattice b A B := by
  intro a
  have hX : ∀ n, (flatten3 b A (X n)).map (reg2 b (a • (1 : Matrix κ κ L))) ≤ flatten3 b A (X n) := fun n => by
    rw [← flatten_map]; exact flatten_le_iff.2 (map_smul_one_le3 a (X n))
  have hb : ∀ n, A.M.rel (B.map (reg2 b (a • (1 : Matrix κ κ L)))) B ≤ u n := fun n => by
    set t := reg2 b (a • (1 : Matrix κ κ L))
    calc A.M.rel (B.map t) B
        ≤ A.M.rel (B.map t) ((flatten3 b A (X n)).map t) + A.M.rel ((flatten3 b A (X n)).map t) B :=
          MeasuredSystem.rel_triangle _ _ _ _
      _ ≤ A.M.rel B (flatten3 b A (X n)) + (A.M.rel ((flatten3 b A (X n)).map t) (flatten3 b A (X n)) +
            A.M.rel (flatten3 b A (X n)) B) := by
          gcongr
          · exact MeasuredSystem.rel_map_le _ _ _ _
          · exact MeasuredSystem.rel_triangle _ _ _ _
      _ = A.M.rel B (flatten3 b A (X n)) + A.M.rel (flatten3 b A (X n)) B := by
          rw [A.M.rel_eq_zero_of_le (hX n), zero_add]
      _ ≤ u n := hle n
  exact A.M.strict (le_antisymm (ge_of_tendsto' hu hb) (by simp))

include b in
theorem tendsto_div_card_zero {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => u n / (Fintype.card D : ℝ≥0∞)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.div_const hu (Or.inr (card_index_ne_zero_ennreal b))
  rwa [ENNReal.zero_div] at h

theorem extended_complete : (extendedMeasured b A).Complete2 where
  up := by
    intro κ _ X hX hXLe7
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.up (fun n => flatten3 b A (X n))
      (fun m n h => flatten_le_iff.2 (hX h)) (iSup_rel_ne_top2 X (fun _ => X 0) hXLe7)
    have hs : BoundedTensorSublattice b A B := bounded_tensor_sublattice_of_rel_tendsto B X _ hBt fun n => le_of_eq (by rw [hB0 n, add_zero])
    refine ⟨unflatten3 B hs, fun n => ?_, ?_⟩
    · show rel b A (X n) (unflatten3 B hs) = 0
      refine rel_eq_zero_iff.2 ?_
      rw [flatten_unflatten]; exact hB0 n
    · show Tendsto (fun n => rel b A (unflatten3 B hs) (X n)) atTop (𝓝 0)
      simp only [rel, flatten_unflatten]
      exact tendsto_div_card_zero (b := b) hBt
  down := by
    intro κ _ X hX hXLe7
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.down (fun n => flatten3 b A (X n))
      (fun m n h => flatten_le_iff.2 (hX h)) (iSup_rel_ne_top2 (fun _ => X 0) X hXLe7)
    have hs : BoundedTensorSublattice b A B := bounded_tensor_sublattice_of_rel_tendsto B X _ hBt fun n => le_of_eq (by rw [hB0 n, zero_add])
    refine ⟨unflatten3 B hs, fun n => ?_, ?_⟩
    · show rel b A (unflatten3 B hs) (X n) = 0
      refine rel_eq_zero_iff.2 ?_
      rw [flatten_unflatten]; exact hB0 n
    · show Tendsto (fun n => rel b A (X n) (unflatten3 B hs)) atTop (𝓝 0)
      simp only [rel, flatten_unflatten]
      exact tendsto_div_card_zero (b := b) hBt

theorem extended_isDimensionTheory : IsStrictCompleteFinite (extendedMeasured b A) where
  strict h := flatten_le_iff.1 (A.M.strict (rel_eq_zero_iff.1 h))
  complete := extended_complete
  fin := (ENNReal.div_lt_top (FiniteRankModel.rel_ne_top _ _) (card_index_ne_zero_ennreal b)).ne

variable (b A) in
def extendedDimension : FiniteRankModel.{0} L := FiniteRankModel.of_dist_le2 (extendedMeasured b A) extended_isDimensionTheory

def flattenHom2 (κ : Type) [Fintype κ] : BoundedLatticeHom ((extendedDimension b A).Sub κ) (A.M.Sub (κ × D)) where
  toFun := flatten3 b A
  map_sup' := flatten_sup2
  map_inf' := flatten_inf
  map_top' := flatten_top
  map_bot' := flatten_bot

include b in
theorem card_index_ne_zero : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem dim_flatten_eq_mul {κ : Type} [Fintype κ] (S : (extendedDimension b A).Sub κ) :
    FiniteRankModel.size2 (flatten3 b A S) = Fintype.card D * FiniteRankModel.size2 S := by
  show (A.M.rel (flatten3 b A S) ⊥).toReal = Fintype.card D *
    (A.M.rel (flatten3 b A S) (flatten3 b A ⊥) / (Fintype.card D : ℝ≥0∞)).toReal
  rw [flatten_bot, ENNReal.toReal_div, ENNReal.toReal_natCast,
    mul_div_assoc', mul_div_cancel_left₀ _ (card_index_ne_zero (b := b))]

theorem extended_mass_eq_one : (extendedDimension b A).mass2 = 1 := by
  have h := dim_flatten_eq_mul (⊤ : (extendedDimension b A).Sub Unit)
  have ht : flatten3 b A (⊤ : (extendedDimension b A).Sub Unit) = ⊤ := flatten_top
  rw [ht, FiniteRankModel.dim_top, A.mass, Fintype.card_prod, Fintype.card_unit, one_mul] at h
  exact (mul_left_cancel₀ (card_index_ne_zero (b := b)) h).symm

end ScalarExtension4

end ZeroEstimates.Field
