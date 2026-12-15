/- Reading edition
Builds cell decompositions of opposite filtration pairs with integer steps, defines a cell
closure operator preserving dimension, top, maps and block sums, and packages it as a
dimension-preserving map.
-/

module
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
import P.Auxiliary.O.OppositeSplittingGradedPieces
import P.Auxiliary.C.ClippedFloorFiltrationMaps

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

structure CellDecomposition (M : FiniteRankModel.{0} K) where
  z : M.F
  z' : M.F
  R : ℕ
  of_equiv2 : Filtration2.IsOpposite z z'
  int : IsIntegerStep z R
namespace CellDecomposition
variable (c : CellDecomposition M)
private theorem cellProjector_spec : JointFiltration.SplitData c.z c.z' c.R (JointFiltration.exists_stepProjectors c.of_equiv2 c.int).choose :=
  (JointFiltration.exists_stepProjectors c.of_equiv2 c.int).choose_spec
theorem boundedBy_dual : IsIntegerStep c.z' c.R := JointFiltration.boundedBy_opposite c.of_equiv2 c.int
theorem smul_box_eq_zero (n : ℕ) : Filtration2.IsOpposite ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.of_equiv2.smul n
def smul (n : ℕ) : CellDecomposition M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.smul_box_eq_zero n, c.int.smul n⟩
def cellClosure (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ productSub fun _ => c.z.step m) ⊔ productSub fun _ => c.z.step (m + 1)) ⊓ productSub fun _ => c.z'.step (-m)
theorem cellClosure_mono (ι : Type) [Fintype ι] : Monotone (c.cellClosure ι) := fun _ _ h => JointFiltration.split_monotone h
theorem dim_cellClosure (ι : Type) [Fintype ι] (S : M.Sub ι) : FiniteRankModel.size2 (c.cellClosure ι S) = FiniteRankModel.size2 S := c.cellProjector_spec.rank_split_eq S
theorem cellClosure_top (ι : Type) [Fintype ι] : c.cellClosure ι ⊤ = ⊤ := c.cellProjector_spec.graph_subgroup_top_eq
theorem cellClosure_bot (ι : Type) [Fintype ι] : c.cellClosure ι ⊥ = ⊥ := c.cellProjector_spec.split_bot
theorem map_cellClosure_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.cellClosure ι A).map t ≤ c.cellClosure κ (A.map t) := c.cellProjector_spec.map_split_le t A
theorem cellClosure_comap_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.cellClosure ι (B.comap2 t) ≤ (c.cellClosure κ B).comap2 t := c.cellProjector_spec.split_comap_le t B
theorem cellClosure_blockSum {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    c.cellClosure (ι ⊕ κ) (A.blockSum B) = (c.cellClosure ι A).blockSum (c.cellClosure κ B) := c.cellProjector_spec.split_sum A B
def pushforward2 : FiniteRankModel.DimensionPreservingMap M M where
  inducedMap ι _ := ⟨c.cellClosure ι, c.cellClosure_mono ι⟩
  rank_split_eq ι _ := c.dim_cellClosure ι
  graph_subgroup_top_eq ι _ := c.cellClosure_top ι
  map_le := c.map_cellClosure_le
  le_comap := c.cellClosure_comap_le
  split_sum := c.cellClosure_blockSum
theorem isCellSplit_cellClosure (S : M.Sub Unit) : Filtration2.IsCellSplit c.z c.z' (c.cellClosure Unit S) := c.cellProjector_spec.split_compatible S
theorem cellClosure_of_isCellSplit {S : M.Sub Unit} (h : Filtration2.IsCellSplit c.z c.z' S) : c.cellClosure Unit S = S := c.cellProjector_spec.split_eq_self_of_compatible h
theorem inner_toFiltration_cell (x : M.F) : pairing2 (c.pushforward2.toFiltration3 x) c.z = pairing2 x c.z := by
  have key : ∀ S : M.Sub Unit, pairing2 (Filtration2.indicator2 (JointFiltration.inducedMap c.z c.z' S)) c.z = pairing2 (Filtration2.indicator2 S) c.z :=
      fun S => by
    have h₁ := c.int.inner_indicator_add_eq_step_sum (JointFiltration.inducedMap c.z c.z' S)
    rw [c.cellProjector_spec.rank_split_eq, Finset.sum_congr rfl fun i _ => c.cellProjector_spec.rank_split_inf_real_step S _] at h₁
    linarith [c.int.inner_indicator_add_eq_step_sum S]
  rw [Filtration2.inner_eq_integral_centered_step, Filtration2.inner_eq_integral_centered_step]
  simp only [show ∀ a, (c.pushforward2.toFiltration3 x).step a = JointFiltration.inducedMap c.z c.z' (x.step a) from fun _ => rfl,
    key]
end CellDecomposition

theorem CellDecomposition.exists_idempotent_of_opposite (c : CellDecomposition M) : ∃ π : ℤ → M.toSubmoduleModel.endomorphismAlgebra, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, SubmoduleModel.Sub.mapEnd (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, SubmoduleModel.Sub.mapEnd (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, SubmoduleModel.Sub.mapEnd (π i) ⊤) ∧
    ∀ S : M.Sub Unit, Filtration2.IsCellSplit c.z c.z' S ↔ ∀ m, S.mapEnd (π m) ≤ S :=
  ⟨JointFiltration.leadingCoefficientSpace _, c.cellProjector_spec.gradedProjector_idempotent, fun _ _ h => c.cellProjector_spec.gradedProjector_mul_eq_zero h, c.cellProjector_spec.sum_gradedProjector_eq_one,
    c.cellProjector_spec.range_gradedProjector, c.cellProjector_spec.step_eq_iSup_graded_ge, c.cellProjector_spec.opposite_step_eq_iSup_graded_le, c.cellProjector_spec.isCellSplit_iff⟩
theorem exists_cellDecomposition_spec {n n' : M.F} (h : Filtration2.IsOpposite n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : CellDecomposition M, c.R = R ∧ c.z = normalizeTrunc R ((δ⁻¹ • n).translate2 θ) ∧
      (∀ S, Filtration2.IsCellSplit n n' S → Filtration2.IsCellSplit c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have hDeltaPos : (0 : ℝ) < δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hδ)
  have hφ := JointFiltration.clippedFloor_admissible (θ := θ) (R := R) hDeltaPos
  have hφ' := JointFiltration.reflectedClippedFloor_admissible (θ := θ) (R := R) hDeltaPos
  rw [← JointFiltration.comp_clippedFloor_eq_normalizeTrunc hDeltaPos n]
  have int : IsIntegerStep (Filtration2.comp _ hφ n) R := JointFiltration.comp_clippedFloor_eq_normalizeTrunc hDeltaPos n ▸ boundedBy_rounded_truncation R _
  exact ⟨⟨_, _, R, h.comp _ hφ hφ', int⟩, rfl, rfl, fun S hS => h.compatible_element_comp _ hφ hφ' hS,
    fun m lo hi => JointFiltration.comp_reflectedClippedFloor_step hDeltaPos n' lo hi⟩
theorem exists_cellDecomposition {n n' : M.F} (h : Filtration2.IsOpposite n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : CellDecomposition M, c.R = R ∧ c.z = normalizeTrunc R ((δ⁻¹ • n).translate2 θ) ∧
      ∀ S, Filtration2.IsCellSplit n n' S → Filtration2.IsCellSplit c.z c.z' S :=
  (exists_cellDecomposition_spec h hδ θ R).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
end LocalModels
namespace PrimeCoordinates
export LocalModels (CellDecomposition)
end PrimeCoordinates
end AuxiliaryTheory
