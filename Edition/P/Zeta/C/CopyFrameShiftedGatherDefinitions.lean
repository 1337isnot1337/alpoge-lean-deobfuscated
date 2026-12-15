/- Reading edition
Defines the shifted residue variables, auxiliary copy-shift gather sum, and combined
gather constructions attached to a copy frame.
-/

module

public import P.Zeta.C.CopyFrameDefinitions

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : ZeroDensityData2 L} (F : E.CopyFrame)

def shiftCopiesGather : E.w.W.M.F := coneSum Finset.univ fun k => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 k)

def reindex2 (j : Fin F.M) : SampleDomain → ResidueVector E.w.D F.q := E.addLiftedResidues F.X (F.coords3 j)

def gatherWithCopies (X₀ : SampleDomain → ResidueVector E.w.D F.q) : E.w.W.M.F := E.ℛ.evalOrZero F.y F.q X₀ ⊞₂ F.cutAtSix

def combinedCopyGather (X₀ : SampleDomain → ResidueVector E.w.D F.q) : E.w.W.M.F :=
  (E.ℛ.evalOrZero F.exceptionRateNNReal F.q X₀ ⊞₂ shiftCopiesGather F) ⊞₂ E.ℛ.evalOrZero F.c F.q X₀



end ZetaTheory.ZeroDensityData2.CopyFrameShift

end
