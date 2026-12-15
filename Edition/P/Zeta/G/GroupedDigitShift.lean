/- Reading edition
Defines the shifted table that applies, for each group element, the digit shift selected
by a grouped residue vector to the underlying grid point.
-/

module
public import P.Zeta.F.FrameGramDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.CoreAssembly2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

def shiftedTable {G : Type} {κ m : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N N₁ : ℕ) (γ : G → weightedSimplex 𝓔 N)
    (D : GroupedIndex G κ m → ZMod N₁) : G → weightedSimplex 𝓔 N :=
  fun g => residualShiftAct (γ g) fun β : CoordIndex2 κ m => D ((g, β.1), β.2)

end CoreAssembly2

end ZetaTheory.BlockIndex3
