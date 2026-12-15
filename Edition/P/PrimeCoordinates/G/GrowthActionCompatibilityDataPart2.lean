/- Reading edition
Packages compatibility data between a growth function and the generator action, linking
transported family values on nonzero directions and nonzero forms to lowered growth sums
and transformed vectors.
-/

module

public import P.PrimeCoordinates.K.KernelLiftCandidateStabilityPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

structure GrowthActionCompatibility (D : WeightedSupportSystem W) (η l : ℝ) (G : LevelFunction W j) where
  T : EquivariantAsymptoticLimit (evenCoordinateAction W j) (truncatedSum G)
  Z : TransportedFamily p T.N
  low_eq : ∀ d : CoordSpace p, d ≠ 0 → Z.F 1 d = T.low (subspaceLiftSum G (Submodule.span (ZMod p) {d}))
  hFirstLayer : ∀ φ, IsAdmissibleForm p φ → Z.H 1 φ = T.inducedMap.toFiltration3 (functionalElement D η l G φ)

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

namespace GrowthActionCompatibility

variable (O : GrowthActionCompatibility D η l G)

abbrev inducedMap (u : W.M.F) : O.T.N.F := O.T.inducedMap.toFiltration3 u

abbrev G' (a : LevelVector p j) : O.T.N.F := O.inducedMap (G.up (j + 1) (evenLinearForm a))

def lowerSumExcept (g : LinearGroup p j) (i : ℕ) : O.T.N.F := O.T.low fun d => ExpansionWitness G g ((Finset.range d).erase i)

end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
