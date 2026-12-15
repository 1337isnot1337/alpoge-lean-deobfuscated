/- Reading edition
Defines individual gathered U terms extended by zero, their tail sums, and tails augmented
by the rescaled weighted X′ partition sum.
-/

module

public import P.Zeta.D.DiscretizationPartitionSums

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.BoundaryTerms
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L}

def gatheredUTerm (F : E.DescentStepData) (i : ℕ) : E.w.W.M.F :=
  if h : i < F.S.r then E.ℛ.evalOrZero (F.e i) F.S.sizeBound3 (fun ω => F.X.U ω ⟨i, h⟩) else 0

def hTLeL (F : E.DescentStepData) (j : ℕ) : E.w.W.M.F :=
  coneSum (Finset.range (F.S.r - j)) fun i => gatheredUTerm F (i + j)

def wt (F : E.DescentStepData) (j : ℕ) : E.w.W.M.F := hTLeL F (j + 1) ⊞₂ (E.A)⁻¹ • F.profileTower

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.BoundaryTerms

end
