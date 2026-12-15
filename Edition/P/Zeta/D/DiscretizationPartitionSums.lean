/- Reading edition
Defines weighted partition sums for auxiliary coordinates and their differences from
derived copies, together with a scaled gathered sum of the auxiliary family.
-/

module

public import P.Zeta.D.DescentStepConfigurationData

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : ZeroDensityData2 L}

def residualDigit (F : E.DescentStepData) (j : Fin F.S.r) : SampleDomain → ResidueVector E.w.D (F.S.N j) :=
  fun ω => F.X.X' j ω - Local2.ModularCascade.castMod (F.S.N j) (F.X.U ω j)

def differencePartitionSum (F : E.DescentStepData) : E.w.W.M.F :=
  coneSum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • partitionValue E.w.W (residualDigit F j)

def auxPartitionSum (F : E.DescentStepData) : E.w.W.M.F :=
  coneSum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • partitionValue E.w.W (fun ω => F.X.U ω j)

def hU8 (F : E.DescentStepData) : E.w.W.M.F :=
  E.A • E.combinedOutput (fun j : Fin F.S.r => F.e j) (fun _ => F.S.sizeBound3) (fun j ω => F.X.U ω j)

end ZetaTheory.ZeroDensityData2.DiscretizationSteps

end
