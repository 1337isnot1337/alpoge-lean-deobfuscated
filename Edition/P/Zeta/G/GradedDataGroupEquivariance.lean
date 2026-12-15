/- Reading edition
Shows that the generic fiber of the support filtration built from integral SL2 matrices
commutes with the group action on the input points, at every nonzero rational direction.
-/

module

public import P.Zeta.C.ControlledApproximationStability
import P.Auxiliary.S.SupportFiltrationTransformationsPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedDataEquivariance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

theorem gradedData_genericFiber_smul {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0) (g : RenamingGroup)
    (y : Fin k → w.A.M.F) (R : ℕ) (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) (hgy : ∀ v, LocalModels.IsIntegerStep (g • y v) R)
    {p : ℚ × ℚ} (hp : p ≠ 0) :
    (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => g • y v) R hgy).supportFiltration.eval2 p = g • (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R hy).supportFiltration.eval2 p := by
  exact LocalModels.support_genericFiber_map_le (w.A.act.hom g) (w.A.hActDim g Unit) (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R hy)
    (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => g • y v) R hgy) rfl (fun v => rfl) p

end ZetaTheory.GradedDataEquivariance
