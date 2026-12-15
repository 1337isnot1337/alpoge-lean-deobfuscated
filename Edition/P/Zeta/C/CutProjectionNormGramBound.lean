/- Reading edition
Bounds the squared norm of a once-cut graded family evaluated at a nondegenerate key by
the inner product of the original family with its cut.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.G.GramBoxEstimates
import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.PrimeCoordinates.C.CutOutWeightProjections
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.CutEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

theorem normFromZero_sq_le_gram {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] (y : StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    norm2 ((TransferCertificate.cutOutInWeight 1 y).Y X) ^ 2 ≤ pairing2 (y.Y X) ((TransferCertificate.cutOutInWeight 1 y).Y X) := by
  show norm2 (cut2 w.A.toEquivariantModel 1 (y.Y X)) ^ 2 ≤ pairing2 (y.Y X) (cut2 w.A.toEquivariantModel 1 (y.Y X))
  have hfX : Invariant2 X (y.Y X) := y.fix X hX
  obtain ⟨B, hB⟩ := DigitPartitionGeometry.exists_signed_digit_expansion2 hX
  have hfw : Invariant2 X (cut2 w.A.toEquivariantModel 1 (y.Y X)) := weight_cut_preserves_fixed hX.1 hfX 1
  have hCutOutProperty : FixedByFiniteCoordStabilizer (cut2 w.A.toEquivariantModel 1 (y.Y X)) := Invariant2.fixed_by_finite_coord_stabilizer hfw hX.1
  have hpc := subcone_projection_estimates (stabilizer_fixed_closed_subcone X).1 (stabilizer_fixed_closed_subcone X).2 (y.Y X ⊞₂ (1 : ℝ≥0) • B.neg2 w.A.toEquivariantModel)
  have hGramCutOutEq : pairing2 (y.Y X ⊞₂ (1 : ℝ≥0) • B.neg2 w.A.toEquivariantModel) (cut2 w.A.toEquivariantModel 1 (y.Y X)) =
      norm2 (cut2 w.A.toEquivariantModel 1 (y.Y X)) ^ 2 := by
    rw [signedStep_eq hB hfX 1]
    exact hpc.2.1
  have hNegAddTopZero : B.neg2 w.A.toEquivariantModel ⊞₂ B.top w.A.toEquivariantModel = 0 := by
    rw [box_comm]
    exact SignedDigitExpansion.of_equiv2 B
  have hp : Orthogonal2 (B.neg2 w.A.toEquivariantModel) (B.top w.A.toEquivariantModel) (y.Y X) := by
    have h := DigitPartitions.orthogonal_top_neg (W := w.A.toEquivariantModel) (DigitPartitions.on_of_fixed hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (Orthogonal2.box_smul_add_and_cancel hNegAddTopZero hp 0 1).2
  rw [zero_add, MetricCone.zero_smul2, MetricCone.box_zero] at hsplit
  have hGramPartitionNonneg : 0 ≤ pairing2 (partitionValue w.A.toEquivariantModel X) (cut2 w.A.toEquivariantModel 1 (y.Y X)) := by
    haveI : Nonempty Γ := ⟨X (Classical.arbitrary SampleDomain)⟩
    haveI : NeZero (Fintype.card Γ) := ⟨Fintype.card_ne_zero⟩
    let e : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
    have hX' : Uniform2 (e ∘ X) := Uniform2.comp hX (PrimeCoordinates.uniform_fibers_equiv e)
    have hF : partitionValue w.A.toEquivariantModel X = partitionValue w.A.toEquivariantModel (e ∘ X) :=
      partitionElement_eq_of_refines (fun ω ω' h => e.injective h) (fun ω ω' h => by simp only [Function.comp_apply, h])
    rw [hF]
    exact gram_nonneg_of_le_self partition_equivariant_polar partition_element_le_self hX' hCutOutProperty
  have hb := inner_box_left_of_compatible (cut2 w.A.toEquivariantModel 1 (y.Y X)) (y.Y X ⊞₂ (1 : ℝ≥0) • B.neg2 w.A.toEquivariantModel)
    ((1 : ℝ≥0) • B.top w.A.toEquivariantModel)
  rw [hsplit, inner_comm _ (y.Y X ⊞₂ (1 : ℝ≥0) • B.neg2 w.A.toEquivariantModel), hGramCutOutEq,
    inner_comm _ ((1 : ℝ≥0) • B.top w.A.toEquivariantModel), inner_smul_left2, SignedDigitExpansion.Is.top (W := w.A.toEquivariantModel) hB,
    inner_comm _ (y.Y X)] at hb
  nlinarith [mul_nonneg (1 : ℝ≥0).coe_nonneg hGramPartitionNonneg]

end ZetaTheory.Filter.CutEstimates
