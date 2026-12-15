/- Reading edition
Defines the three metric-cone box sums used in the descent-step comparison, namely the
split profile tower, the complementary box sum for an auxiliary map, and the augmented
descent-step sum.
-/

module

public import P.Zeta.D.DescentStepConfigurationData

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : ZeroDensityData2 L}

def splitProfileTower (F : E.DescentStepData) : E.w.W.M.F :=
  coneSum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • partitionValue E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

def complementTowerSum (F : E.DescentStepData) {m : ℕ} (C : SampleDomain → Fin m) : E.w.W.M.F :=
  (coneSum Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • partitionValue E.w.W (F.X.H j)) ⊞₂
    (F.σ 0).toNNReal • partitionValue E.w.W C

def augmentedDescentSum (F : E.DescentStepData) : E.w.W.M.F := F.digitPartitionSum ⊞₂ (F.σ 0).toNNReal • partitionValue E.w.W F.X.A

end ZetaTheory.ZeroDensityData2.DescentStepComparison

end
