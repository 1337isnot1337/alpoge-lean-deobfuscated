/- Reading edition
Shows that cutting out a fixed vector shifted by θ times the partition element returns it,
and hence the cut-out of a scaled family plus a constant is exactly controlled.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging
import P.PrimeCoordinates.C.CutOutWeightProjections
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.PrimeCoordinates.F.FixedPointProjectionStabilizer
import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics
import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.CutOutApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

private theorem cutOut_add_partition_eq {Γ : Type} [Fintype Γ] (θ : ℝ≥0) {X : SampleDomain → Γ} (hX : Uniform2 X)
    {v : w.A.M.F} (hWitness : Invariant2 X v) :
    cut2 w.A.toEquivariantModel θ (v ⊞₂ θ • partitionValue w.A.toEquivariantModel X) = v := by
  obtain ⟨B, hB⟩ := DigitPartitionGeometry.exists_signed_digit_expansion2 hX
  have hSmulPartitionFixed : Invariant2 X (θ • partitionValue w.A.toEquivariantModel X) := (stabilizer_fixed_closed_subcone X).1.smul θ _ (partitionElement_fixedByStabilizer hX.1)
  have hu : Invariant2 X (v ⊞₂ θ • partitionValue w.A.toEquivariantModel X) := (stabilizer_fixed_closed_subcone X).1.box _ hWitness _ hSmulPartitionFixed
  rw [signedStep_eq hB hu θ, ← SignedDigitExpansion.Is.top (W := w.A.toEquivariantModel) hB]
  have hTopAddEqZero : B.top w.A.toEquivariantModel ⊞₂ B.neg2 w.A.toEquivariantModel = 0 := SignedDigitExpansion.of_equiv2 B
  have hp : Orthogonal2 (B.top w.A.toEquivariantModel) (B.neg2 w.A.toEquivariantModel) v :=
    DigitPartitions.orthogonal_top_neg (DigitPartitions.on_of_fixed hB hWitness)
  have h1 := (Orthogonal2.box_smul_add_and_cancel hTopAddEqZero hp 0 θ).2
  rw [zero_add, MetricCone.zero_smul2, MetricCone.box_zero] at h1
  rw [h1]
  exact EquivariantIndependence.proj_eq_of_gram_bounds (stabilizer_fixed_closed_subcone X).1 (stabilizer_fixed_closed_subcone X).2 hWitness (fun v _ => le_rfl) (inner_self _).ge

theorem controlledApprox_const_add_zero {Γ : Type} [Fintype Γ] (y : StructuralData w Γ) (K : ℝ≥0) :
    TransferCertificate.ControlledApprox (TransferCertificate.cutOutInWeight K (TransferCertificate.add (y.smul K) (StructuralData.scaledPartitionFamily K))) (y.smul K) 0 := by
  intro X hX
  have hWitness : Invariant2 X ((y.smul K).Y X) := (y.smul K).fix X hX
  have h : (TransferCertificate.cutOutInWeight K (TransferCertificate.add (y.smul K) (StructuralData.scaledPartitionFamily K))).Y X = (y.smul K).Y X :=
    cutOut_add_partition_eq K hX hWitness
  rw [h, dist_self]

end ZetaTheory.Filter.CutOutApprox
