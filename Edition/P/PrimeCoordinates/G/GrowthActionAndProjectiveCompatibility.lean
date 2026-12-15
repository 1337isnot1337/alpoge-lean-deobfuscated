/- Reading edition
Packages compatibility between a growth action and projective data on vectors and linear
functionals, and defines a lower filtration omitting one transformed coordinate.
-/

module

public import P.PrimeCoordinates.E.ElementaryLiftFunctional

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

structure GrowthActionCompatibility (D : WeightedSupportSystem W) (η l : ℝ) (G : LevelFunction W j) where
  T : EquivariantAsymptoticLimit (evenCoordinateAction W j) (hasOppositePairs G)
  Z : TransportedFamily p T.N
  hFiberLow : ∀ d : CoordSpace p, d ≠ 0 → Z.F 1 d = T.low (subspaceLiftSum G (Submodule.span (ZMod p) {d}))
  hGraphFiltration : ∀ φ, IsAdmissibleForm p φ → Z.H 1 φ = T.inducedMap.toFiltration3 (functionalElement D η l G φ)

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}
namespace GrowthActionCompatibility
variable (O : GrowthActionCompatibility D η l G)
abbrev inducedMap (u : W.M.F) : O.T.N.F := O.T.inducedMap.toFiltration3 u
abbrev G' (a : LevelVector p j) : O.T.N.F := O.inducedMap (G.up (j + 1) (evenLinearForm a))
def lowerSumExcept (g : LinearGroup p j) (i : ℕ) : O.T.N.F := O.T.low fun d => transformedGrowthSum G g ((Finset.range d).erase i)
end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
