/- Reading edition
Proves that any pair of maps modulo pⁿ forming a frame at a projective point for a
nondegenerate pair is itself jointly nondegenerate.
-/

module
public import P.ZeroEstimates.S.StabilizerInvarianceOfLayeredSums
public import P.PrimeCoordinates.P.PairingBoxLowerBoundExistence
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.ConeLemmas
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {n : ℕ} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem IsAdaptedProjectiveBasis.exists_uniform_multiplier_of_lifts {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L')
    (hE : Uniform2 (pair2 E₁ E₂)) : Uniform2 (pair2 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact DigitPartitions.nondegenerate_unit_matrix_transform hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

end ZeroEstimates.Cone.ConeLemmas
