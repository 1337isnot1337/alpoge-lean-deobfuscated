/- Reading edition
EquivariantEmbedding.toFiltration3 is an isometry preserving pairing2, box sums,
firstMoment, truncations, and CancelsOnSteps. Over an infinite perfect characteristic p
field for finitaryGL p, it preserves projectiveStarNorm and transfers pair invariants.
-/

module

public import P.PrimeCoordinates.P.ProjectiveStarNormAndExtremality

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EmbeddingTransfer
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}

section Hom
variable {Γ : Type} [Group Γ] {a : GroupAction2 Γ M} {b : GroupAction2 Γ N} (i : EquivariantEmbedding a b)
theorem isometry_toFiltration : Isometry i.toFiltration3 := isometry_mapFiltration _ _
theorem dist_toFiltration (x y : M.F) : dist (i.toFiltration3 x) (i.toFiltration3 y) = dist x y := (isometry_toFiltration i).dist_eq x y
theorem gram_toFiltration2 (x y : M.F) : pairing2 (i.toFiltration3 x) (i.toFiltration3 y) = pairing2 x y := gram_mapFiltration _ _ x y
theorem normFromZero_toFiltration (x : M.F) : norm2 (i.toFiltration3 x) = norm2 x := norm_mapFiltration _ _ x
theorem toFiltration_box (x y : M.F) : i.toFiltration3 (x ⊞₂ y) = i.toFiltration3 x ⊞₂ i.toFiltration3 y := isoTransfer_add _ _ x y
theorem toFiltration_smul2 (t : ℝ≥0) (x : M.F) : i.toFiltration3 (t • x) = t • i.toFiltration3 x := isoTransfer_smul _ _ t x
theorem firstMoment_toFiltration2 (x : M.F) : (i.toFiltration3 x).firstMoment = x.firstMoment := firstMoment_mapFiltration _ _ x
theorem toFiltration_truncate (A : ℝ≥0) (x : M.F) : i.toFiltration3 (x.truncate2 A) = (i.toFiltration3 x).truncate2 A := isoTransfer_truncate _ _ A x
theorem cancelsOnSteps_toFiltration_iff {x y z : M.F} : Filtration2.CancelsOnSteps (i.toFiltration3 x) (i.toFiltration3 y) (i.toFiltration3 z) ↔ Filtration2.CancelsOnSteps x y z := mapFiltration_cancelsOnSteps_iff _ _
theorem dist_toFiltration_truncate (A : ℝ≥0) (x : M.F) : dist (i.toFiltration3 x) ((i.toFiltration3 x).truncate2 A) = dist x (x.truncate2 A) := by
  rw [← toFiltration_truncate, dist_toFiltration]
end Hom

variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
theorem projectiveStarNorm_toFiltration (i : EquivariantEmbedding a b) (z : OnePoint (ZMod p) → M.F) : projectiveStarNorm (fun s => i.toFiltration3 (z s)) = projectiveStarNorm z := projectiveStarNorm_map _ _ z
theorem transfer_vectorStarAtInfinity (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) : (X.transfer3 i).vectorStarAtInfinity = i.toFiltration3 X.vectorStarAtInfinity :=
  supportFiberLimit_map p _ _ _ i.hom (i.size2 Unit)
theorem transfer_doubleLowerThreshold (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) : (X.transfer3 i).vectorStarNormSq = X.vectorStarNormSq := by
  rw [EquivariantFiltrationPair.vectorStarNormSq, transfer_vectorStarAtInfinity, normFromZero_toFiltration, EquivariantFiltrationPair.vectorStarNormSq]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem transfer_V_prime (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) : (X.transfer3 i).V' = i.toFiltration3 X.V' := (toFiltration_box i _ _).symm

end AuxiliaryTheory.PrimeCoordinates.EmbeddingTransfer
