/- Reading edition
Packages compatibility data between growth data and a group action, recording that the
auxiliary filtration agrees with lowered values on spans and with the mapped generator on
admissible inputs.
-/

module

public import P.AuxiliaryBounds.F.FunctionalElementCutoffIndependence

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

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

structure GrowthLiftData (D : WeightedSupportData W) (η l : ℝ) (G : DigitFamily W j) where
  T : EquivariantAsymptoticLimit (evenAction W j) (initialLiftSum G)
  Z : TransportedFamily p T.N
  low_eq : ∀ d : CoordSpace p, d ≠ 0 → Z.F 1 d = T.low (levelContribution G (Submodule.span (ZMod p) {d}))
  heightEq : ∀ φ, IsAdmissibleForm p φ → Z.H 1 φ = T.inducedMap.toFiltration3 (hyperplaneLift D η l G φ)

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}

namespace GrowthLiftData

variable (O : GrowthLiftData D η l G)

abbrev inducedMap (u : W.M.F) : O.T.N.F := O.T.inducedMap.toFiltration3 u

abbrev G' (a : PrimePowerCoordSpace p j) : O.T.N.F := O.inducedMap (G.up (j + 1) (evenForm a))

def coordinateOpposite (g : LinearGroup p j) (i : ℕ) : O.T.N.F := O.T.low fun d => basisLiftSum G g ((Finset.range d).erase i)

end GrowthLiftData

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
