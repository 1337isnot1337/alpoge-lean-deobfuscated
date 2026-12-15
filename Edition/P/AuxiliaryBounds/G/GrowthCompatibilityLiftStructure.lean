/- Reading edition
Defines a lift of growth-action compatibility data, packaging equivariance, a scaled upper
bound, gram identities, a graph subgroup condition and controlled approximation by prefix
partition sums.
-/

module

public import P.AuxiliaryBounds.G.GrowthActionCompatibilityExistence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}

structure GrowthLiftData.Lift (O : GrowthLiftData D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (q : DigitFamily W (j + 1)) : Prop where
  weight3 : isAdmissibleWeight p γ
  symmetric2 : EquivariantPolarFamily q
  le : Le q fun E => ϱ • partitionValue W E
  hGram4 : ∀ L, Uniform2 L → pairing2 (q L) (G.up (j + 1) L) = ϱ * (j * logWindowWidth η)
  inducedMap : O.inducedMap (q (evenForm (basisVector 0))) = ϱ • O.G' (basisVector 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  controlled_approx_of_same_point : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (j + 1) L) (q L) (degree4 D η l j ϱ γ L)

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
