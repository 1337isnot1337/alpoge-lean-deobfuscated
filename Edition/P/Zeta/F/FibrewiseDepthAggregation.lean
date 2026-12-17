/- Reading edition
Defines the depth function on a base index obtained by summing the depths of all fibre
indices above it, and the cone sum over base indices of the evaluated weight level sets
of those summed depths.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.ZeroDensityData2

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : ZeroDensityData2 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def fibreDepthSum (matrixBlock : κ → ι) (f : κ → DepthProfile L) (b : ι) : DepthProfile L :=
  fun τ j => ∑ k ∈ Finset.univ.filter (fun k => matrixBlock k = b), f k τ j

def fibreGatherSum (matrixBlock : κ → ι) (f : κ → DepthProfile L) (q' : ℕ) [NeZero q'] (blockPoints : ι → SampleDomain → ResidueVector E.w.D q') : E.w.W.M.F :=
  coneSum Finset.univ fun b => E.ℛ.evalOrZero (E.weightLevelSet (fibreDepthSum matrixBlock f b)) q' (blockPoints b)

end ZetaTheory.ZeroDensityData2

end
