/- Reading edition
Proves that the stabilizer projection and the weight cut-out operation commute with
nonnegative scalar multiplication, so shifting a scaled family agrees with scaling the
shifted family up to zero error.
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
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Full2.SaturationEstimates.RampProfileFacts

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ]

theorem stabilizerProj_smul5 (Z : SampleDomain → Γ) (c : ℝ≥0) (z : w.A.M.F) : stabilizerProj Z (c • z) = c • stabilizerProj Z z := by
  have hp := subcone_projection_estimates (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 z
  have hp1 : Invariant2 Z (stabilizerProj Z z) := hp.1
  have hp2 : pairing2 z (stabilizerProj Z z) = norm2 (stabilizerProj Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, Invariant2 Z u → pairing2 z u ≤ pairing2 (stabilizerProj Z z) u := fun u hu => hp.2.2.1 u hu
  refine EquivariantIndependence.proj_eq_of_gram_bounds (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 ((stabilizer_fixed_closed_subcone Z).1.smul c _ hp1)
    (fun v hv => ?_) ?_
  · rw [MetricCone.inner_smul_left2, MetricCone.inner_smul_left2]
    exact mul_le_mul_of_nonneg_left (hp3 v hv) (NNReal.coe_nonneg c)
  · rw [MetricCone.normOf_smul, MetricCone.inner_smul_smul, hp2]
    exact le_of_eq (by ring)

theorem cutOut_smul3 {X : SampleDomain → Γ} (hX : Uniform2 X) {u : w.A.M.F} (hu : Invariant2 X u) (θ c : ℝ≥0) :
    cut2 w.A.toEquivariantModel (c * θ) (c • u) = c • cut2 w.A.toEquivariantModel θ u := by
  obtain ⟨B, hB⟩ := DigitPartitionGeometry.exists_signed_digit_expansion2 hX
  have hcu : Invariant2 X (c • u) := (stabilizer_fixed_closed_subcone X).1.smul c _ hu
  rw [signedStep_eq hB hcu (c * θ), signedStep_eq hB hu θ, mul_smul, ← MetricCone.smul_box, stabilizerProj_smul5]

theorem approxShift_smul_commute (c θ : ℝ≥0) (y : StructuralData w Γ) :
    ControlledApprox (cutOutInWeight (c * θ) (StructuralData.smul c y)) (StructuralData.smul c (cutOutInWeight θ y)) 0 := by
  intro X hX
  show dist (cut2 w.A.toEquivariantModel (c * θ) (c • y.Y X)) (c • cut2 w.A.toEquivariantModel θ (y.Y X)) ≤ 0
  rw [cutOut_smul3 hX (y.fix X hX) θ c, dist_self]

end ZetaTheory.Full2.SaturationEstimates.RampProfileFacts
