/- Reading edition
Proves that a frame at a prime transfers nondegeneracy from a pair of residue maps to the
associated pair of lifted maps.
-/

module
public import P.AuxiliaryBounds.C.ConeStabilizerFixedness
public import P.AuxiliaryBounds.P.PairingBoxLowerBoundExistence
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.Invariance2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem IsAdaptedProjectiveBasis.exists_uniform_multiplier_of_lifts {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L')
    (hE : Uniform2 (pair2 E₁ E₂)) : Uniform2 (pair2 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact DigitPartitions.nondegenerate_ratio_of_unit_matrix hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

end ZeroEstimates.Cone.Invariance2
