/- Reading edition
Defines a lift of growth action compatibility by imposing equivariance, partition bounds,
Gram identities, a graph subgroup identity, and approximation conditions.
-/

module

public import P.PrimeCoordinates.G.GrowthActionCompatibilityExistencePart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

structure GrowthActionCompatibility.Lift (O : GrowthActionCompatibility D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (q : LevelFunction W (j + 1)) : Prop where
  weight3 : isAdmissibleWeight p γ
  symmetric2 : EquivariantPolarFamily q
  le : Le q fun E => ϱ • partitionValue W E
  gram_eq3 : ∀ L, Uniform2 L → pairing2 (q L) (G.up (j + 1) L) = ϱ * (j * dyadicScale η)
  inducedMap : O.inducedMap (q (evenLinearForm (basisVector 0))) = ϱ • O.G' (basisVector 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  controlled_approx_of_same_point : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (j + 1) L) (q L) (degree4 D η l j ϱ γ L)

end AuxiliaryTheory.PrimeCoordinates
