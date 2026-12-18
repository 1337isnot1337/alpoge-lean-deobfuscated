/- Reading edition
Defines CellDecomposition from opposite filtrations with integer step R, dimension-preserving
cellSplit preserving c.z pairings, and orthogonal idempotents characterizing IsCellSplit.
Builds decompositions from opposite pairs via normalizeTrunc (δ ≠ 0).
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
import P.Auxiliary.G.GradedSplittingOfFiltrations
import P.Auxiliary.C.ClippedFloorFiltrationComposition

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
  isOpposite : Filtration2.IsOpposite z z'
  int : IsIntegerStep z R
namespace CellDecomposition
variable (c : CellDecomposition M)
theorem boundedBy_dual : IsIntegerStep c.z' c.R := OppositeSplitting.isIntegerStep_opposite c.isOpposite c.int
theorem isOpposite_smul (n : ℕ) : Filtration2.IsOpposite ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.isOpposite.smul n
def smul (n : ℕ) : CellDecomposition M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.isOpposite_smul n, c.int.smul n⟩
def cellSplit (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ productSub fun _ => c.z.step m) ⊔ productSub fun _ => c.z.step (m + 1)) ⊓ productSub fun _ => c.z'.step (-m)
private theorem cellProjector_spec : OppositeSplitting.SplitData c.z c.z' c.R
    (OppositeSplitting.exists_stepProjectors c.isOpposite c.int).choose :=
  (OppositeSplitting.exists_stepProjectors c.isOpposite c.int).choose_spec
theorem cellSplit_mono (ι : Type) [Fintype ι] : Monotone (c.cellSplit ι) := OppositeSplitting.split_monotone
theorem dim_cellSplit (ι : Type) [Fintype ι] (S : M.Sub ι) : FiniteRankModel.relativeDimension (c.cellSplit ι S) =
    FiniteRankModel.relativeDimension S := c.cellProjector_spec.rank_split_eq S
theorem cellSplit_top (ι : Type) [Fintype ι] : c.cellSplit ι ⊤ = ⊤ := c.cellProjector_spec.split_top
theorem cellSplit_bot (ι : Type) [Fintype ι] : c.cellSplit ι ⊥ = ⊥ := c.cellProjector_spec.split_bot
theorem map_cellSplit_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.cellSplit ι A).map t ≤ c.cellSplit κ (A.map t) := c.cellProjector_spec.map_split_le t A
theorem cellSplit_comap_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.cellSplit ι (B.comap2 t) ≤ (c.cellSplit κ B).comap2 t := c.cellProjector_spec.split_comap_le t B
theorem cellSplit_blockSum {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    c.cellSplit (ι ⊕ κ) (A.blockSum B) = (c.cellSplit ι A).blockSum (c.cellSplit κ B) := c.cellProjector_spec.split_sum A B
def pushforward2 : FiniteRankModel.DimensionPreservingMap M M where
  inducedMap ι _ := ⟨c.cellSplit ι, c.cellSplit_mono ι⟩
  rank_split_eq ι _ := c.dim_cellSplit ι
  split_top ι _ := c.cellSplit_top ι
  map_le := c.map_cellSplit_le
  le_comap := c.cellSplit_comap_le
  split_sum := c.cellSplit_blockSum
theorem isCellSplit_cellSplit (S : M.Sub Unit) : Filtration2.IsCellSplit c.z c.z' (c.cellSplit Unit S) :=
    c.cellProjector_spec.split_compatible S
theorem cellSplit_of_isCellSplit {S : M.Sub Unit} (h : Filtration2.IsCellSplit c.z c.z' S) : c.cellSplit Unit S = S :=
    c.cellProjector_spec.split_eq_self_of_compatible h
theorem inner_toFiltration_cell (x : M.F) : pairing2 (c.pushforward2.toFiltration3 x) c.z = pairing2 x c.z := by
  have law : Filtration2.jointMeasure (c.pushforward2.toFiltration3 x) c.z = Filtration2.jointMeasure x c.z :=
      Filtration2.jointMeasure_unique _ _ fun a b =>
    (Filtration2.jointMeasure_Ici_prod_Ici x c.z a b).trans (c.cellProjector_spec.rank_split_inf_real_step (x.step a) b).symm
  rw [Filtration2.inner_eq_integral_mul, Filtration2.inner_eq_integral_mul, law]
end CellDecomposition

theorem CellDecomposition.exists_idempotent_of_opposite (c : CellDecomposition M) : ∃ π : ℤ →
    M.toSubmoduleModel.endomorphismAlgebra, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, SubmoduleModel.Sub.mapEnd (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, SubmoduleModel.Sub.mapEnd (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m,
        SubmoduleModel.Sub.mapEnd (π i) ⊤) ∧
    ∀ S : M.Sub Unit, Filtration2.IsCellSplit c.z c.z' S ↔ ∀ m, S.mapEnd (π m) ≤ S :=
  have h := c.cellProjector_spec
  ⟨OppositeSplitting.diffProj _, h.gradedProjector_idempotent, fun _ _ => h.gradedProjector_mul_eq_zero,
      h.sum_gradedProjector_eq_one, h.range_gradedProjector, h.step_eq_iSup_graded_ge, h.opposite_step_eq_iSup_graded_le,
    h.isCellSplit_iff⟩
theorem exists_cellDecomposition_spec {n n' : M.F} (h : Filtration2.IsOpposite n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : CellDecomposition M, c.R = R ∧ c.z = normalizeTrunc R ((δ⁻¹ • n).translate2 θ) ∧
      (∀ S, Filtration2.IsCellSplit n n' S → Filtration2.IsCellSplit c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have pos : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ.bot_lt
  have eq := OppositeSplitting.comp_clippedFloor_eq_normalizeTrunc (θ := θ) (R := R) pos n
  exact ⟨⟨_, _, R, h.comp _ (OppositeSplitting.clippedFloor_admissible pos)
      (OppositeSplitting.reflectedClippedFloor_admissible pos), eq ▸ boundedBy_rounded_truncation R _⟩, rfl, eq,
    fun _ => h.compatible_element_comp _ (OppositeSplitting.clippedFloor_admissible pos)
        (OppositeSplitting.reflectedClippedFloor_admissible pos), fun _ =>
        OppositeSplitting.comp_reflectedClippedFloor_step pos n'⟩
theorem exists_cellDecomposition {n n' : M.F} (h : Filtration2.IsOpposite n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : CellDecomposition M, c.R = R ∧ c.z = normalizeTrunc R ((δ⁻¹ • n).translate2 θ) ∧
      ∀ S, Filtration2.IsCellSplit n n' S → Filtration2.IsCellSplit c.z c.z' S :=
  (exists_cellDecomposition_spec h hδ θ R).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1⟩
end LocalModels
namespace PrimeCoordinates
export LocalModels (CellDecomposition)
end PrimeCoordinates
end AuxiliaryTheory
