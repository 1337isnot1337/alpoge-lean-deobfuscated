/- Reading edition
Defines approximate step fibers with equivariance, moment and pairing bounds, establishes
invariance of two associated filtrations, and transports the data along
dimension-preserving equivariant maps.
-/

module

public import P.PrimeCoordinates.P.ProjectiveStarNormAndExtremality
public import P.PrimeCoordinates.D.DimensionUltraproductsAndExtensions
import P.PrimeCoordinates.S.ShiftedActionAndTransitivityLemmas
import P.PrimeCoordinates.E.EquivariantEmbeddingInvariants

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {a₂ : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair
def sectionMassDefect (x x' z : M.F) : ℝ := -(pairing2 z x + pairing2 z x')
structure EquivariantFamilyData (X : EquivariantFiltrationPair a) (ε : ℝ) where
  H : CoordSpace p → M.F
  G_equivariant : ∀ (g : finitaryGL p) j, j ≠ 0 → a.toFiltration3 (reindexHom p succEmbedding g) (H j) = H (g.1 j)
  H_smul_weight : ∀ (c : ZMod p) j, c ≠ 0 → H (c • j) = H j
  tail : ∀ A, dist (H (e p 0)) ((H (e p 0)).truncate2 A) ≤ dist X.vectorStarAtInfinity (X.vectorStarAtInfinity.truncate2 A) + ε
  norm : |norm2 (H (e p 0)) - norm2 X.vectorStarAtInfinity| ≤ ε
  mean : |(H (e p 0)).mean2| ≤ ε
  admissibleMultiplicityFamilies : ∀ i ≤ 2, sectionMassDefect (X.f i) (X.h i) (H (e p 0)) ≤ ε
  compatibility : |pairing2 (H (e p 0)) (X.f 0) + pairing2 (H (e p 0)) (X.f 1) - (p + 1) * norm2 (X.f 0) ^ 2| ≤ ε
  importedPlaneHeightTheorem : (p ^ 2 + p + 1) * (X.doubleLowerThreshold - p * norm2 (X.f 0) ^ 2) ≤
    projectiveStarNorm (fun s => H (projectiveVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 + ε
namespace EquivariantFamilyData
variable {X : EquivariantFiltrationPair a} {ε : ℝ} (Φ : EquivariantFamilyData X ε)
abbrev H₀ : M.F := Φ.H (e p 0)
def b : M.F := vertexProduct fun n => Φ.H (e p n)
def shiftedVertexProduct : M.F := Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.h 0
def sig : M.F := Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V'
def g : ℝ := pairing2 Φ.H₀ (X.f 0) - (p + 1) * norm2 (X.f 0) ^ 2 / 2
def HasDefectBound (G : EquivariantFiltrationPair a) (η : ℝ) : Prop := ∀ i ≤ 2, sectionMassDefect (G.f i) (G.h i) Φ.H₀ ≤ η
def SlotIndex (η : ℝ) (Z : M.F) : Prop :=
  X.cancelsAt 0 Z → ∑ s, pairing2 (X.F (projectiveVector s)) Z - η * norm2 Z ≤ pairing2 Φ.H₀ Z
def CoordIndex (η : ℝ) (Y : EquivariantFiltrationPair a) : Prop :=
  X.cancelsAt 0 (Y.f 0) → Y.doubleLowerThreshold ≤ X.doubleLowerThreshold + 2 * (p + 1) * pairing2 Φ.H₀ (Y.f 0 ⊞₂ X.h 0) +
    2 * ((p + 1) * norm2 (Y.f 0 ⊞₂ X.h 0)) ^ 2 + η * (1 + norm2 (Y.f 0 ⊞₂ X.h 0)) ^ 2
def BoundedTensorSublattice (η : ℝ) : Prop :=
  ∀ (N : FiniteRankModel.{0} K) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteRankModel.size2 (M := N) (φ.app ι A) = FiniteRankModel.size2 A) (n n' : N.F), Filtration2.IsOpposite n n' →
    (∀ x, Filtration2.CancelsOnSteps n n' (FiniteRankModel.mapFiltration φ (h Unit) x)) →
    ∑ s, pairing2 (FiniteRankModel.mapFiltration φ (h Unit) (X.F (projectiveVector s))) n - η * norm2 n ≤ pairing2 (FiniteRankModel.mapFiltration φ (h Unit) Φ.H₀) n
theorem pairwise_H_basis : IsSwapSymmetric fun n => Φ.H (e p n) := fun i j =>
  ⟨a.toFiltration3 (reindexHom p succEmbedding (swapCoords p i j)), ResidualDecomposition.isometry_action a _, ResidualDecomposition.arithmeticAction_smul_apply a _, fun n => by
    rw [Φ.G_equivariant _ _ (e_ne_zero2 n), ResidualDecomposition.swapCoords_e]⟩
theorem action_b_eq (g : finitaryGL p) : a.toFiltration3 (reindexHom p succEmbedding g) Φ.b = Φ.b := by
  refine Φ.pairwise_H_basis.limit_fixed_of_eventually_fixed (ResidualDecomposition.isometry_action a _) ?_
  filter_upwards [g.2] with n hn
  rw [Φ.G_equivariant _ _ (e_ne_zero2 n), hn]
theorem action_shiftedVertexProduct_eq (g : finitaryGL p) : a.toFiltration3 (reindexHom p succEmbedding g) Φ.shiftedVertexProduct = Φ.shiftedVertexProduct := by
  rw [shiftedVertexProduct, ResidualDecomposition.action_box, ResidualDecomposition.arithmeticAction_smul_apply, Φ.action_b_eq, ResidualDecomposition.action_reindexSucc_h_zero]
variable [IsAlgClosed K] (hM : M.mass2 = 1)
open EmbeddingTransfer
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
include hM in
theorem exists_hom_of_kernel_preserving (i : EquivariantEmbedding a a₂) : ∃ Φ' : EquivariantFamilyData (X.transfer3 i) ε, ∀ j, Φ'.H j = i.toFiltration3 (Φ.H j) := by
  refine ⟨{
    H j := i.toFiltration3 (Φ.H j)
    G_equivariant g j hj := by rw [← i.toFiltration_equivariant, Φ.G_equivariant g j hj]
    H_smul_weight c j hc := by rw [Φ.H_smul_weight c j hc]
    tail A := by
      rw [transfer_vectorStarAtInfinity, dist_toFiltration_truncate, dist_toFiltration_truncate]
      exact Φ.tail A
    norm := by
      rw [transfer_vectorStarAtInfinity, normFromZero_toFiltration, normFromZero_toFiltration]
      exact Φ.norm
    mean := by
      rw [firstMoment_toFiltration2]
      exact Φ.mean
    admissibleMultiplicityFamilies n hn := by simpa only [sectionMassDefect, transfer_F, transfer_H, gram_toFiltration2] using Φ.admissibleMultiplicityFamilies n hn
    compatibility := by simpa only [transfer_F, gram_toFiltration2, normFromZero_toFiltration] using Φ.compatibility
    importedPlaneHeightTheorem := ?_ }, fun _ => rfl⟩
  simpa only [transfer_doubleLowerThreshold, transfer_F, transfer_H, normFromZero_toFiltration, ← toFiltration_smul2, ← toFiltration_box, fiber_norm_map] using Φ.importedPlaneHeightTheorem
def map (i : EquivariantEmbedding a a₂) : EquivariantFamilyData (X.transfer3 i) ε := (Φ.exists_hom_of_kernel_preserving hM i).choose
theorem map_H (i : EquivariantEmbedding a a₂) (j) : (Φ.map hM i).H j = i.toFiltration3 (Φ.H j) := (Φ.exists_hom_of_kernel_preserving hM i).choose_spec j
theorem map_b2 (i : EquivariantEmbedding a a₂) : (Φ.map hM i).b = i.toFiltration3 Φ.b := by
  rw [b, b, Φ.pairwise_H_basis.isometry_map_limit (isometry_toFiltration i)]
  exact congrArg vertexProduct (funext fun n => Φ.map_H hM i _)
theorem map_shiftedVertexProduct (i : EquivariantEmbedding a a₂) : (Φ.map hM i).shiftedVertexProduct = i.toFiltration3 Φ.shiftedVertexProduct := by
  rw [shiftedVertexProduct, shiftedVertexProduct, map_b2, toFiltration_box, toFiltration_smul2]
  rfl
theorem map_sig (i : EquivariantEmbedding a a₂) : (Φ.map hM i).sig = i.toFiltration3 Φ.sig := by
  rw [sig, sig, H₀, map_H, toFiltration_box, toFiltration_smul2, transfer_V_prime]
theorem map_defect_bound (i : EquivariantEmbedding a a₂) {G η} (h : Φ.HasDefectBound G η) : (Φ.map hM i).HasDefectBound (G.transfer3 i) η := fun n hn => by
  simpa only [sectionMassDefect, map_H, transfer_F, transfer_H, gram_toFiltration2] using h n hn
end EquivariantFamilyData
def EquivariantFamilyData.Good {X : EquivariantFiltrationPair a₂} (Φ : EquivariantFamilyData X 0) (i : EquivariantEmbedding a a₂) : Prop :=
  (∀ Z, Φ.SlotIndex 0 (i.toFiltration3 Z)) ∧ ∀ Y : EquivariantFiltrationPair a, Φ.CoordIndex 0 (Y.transfer3 i)

end AuxiliaryTheory.PrimeCoordinates
