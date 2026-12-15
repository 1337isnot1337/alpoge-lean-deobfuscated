/- Reading edition
Proves that the renaming group action commutes with taking the centered generic fibre of
graded data built from determinant one integral matrices and normalized truncations of the
inputs.
-/

module

public import P.ZeroEstimates.P.ProportionalPairsAndIntegerMatrixData
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.Auxiliary.S.SupportFiltrationTransformationsPart2
public import P.PrimeCoordinates.P.ProjectiveChartInterpolation
public import P.Auxiliary.T.TwistedEnergyUnderRenamingAction

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate.RenamingEquivariance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem centered_fiber_smul_comm {A : ArithmeticModel} {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0) (R : ℕ) (x : Fin k → A.M.F)
    (g : RenamingGroup) (p : ℚ × ℚ) :
    g • ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => LocalModels.normalizeTrunc R (x v)) R fun v => LocalModels.boundedBy_rounded_truncation R _).supportFiltration.eval2 p).center2 =
      ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => LocalModels.normalizeTrunc R (g • x v)) R fun v => LocalModels.boundedBy_rounded_truncation R _).supportFiltration.eval2 p).center2 := by
  have hz : ∀ v, (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => LocalModels.normalizeTrunc R (g • x v)) R fun v => LocalModels.boundedBy_rounded_truncation R _).z v =
      FiniteRankModel.mapFiltration (A.act.hom g) (A.hActDim g Unit)
        ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => LocalModels.normalizeTrunc R (x v)) R fun v => LocalModels.boundedBy_rounded_truncation R _).z v) := fun v => by
    show LocalModels.normalizeTrunc R (g • x v) = FiniteRankModel.mapFiltration (A.act.hom g) (A.hActDim g Unit) (LocalModels.normalizeTrunc R (x v))
    rw [EquivariantModel.smul_eq_actOn]
    exact (FibreLimits.normalizeTrunc_hom_map (A.act.hom g) (A.hActDim g Unit) R (x v)).symm
  rw [LocalModels.support_genericFiber_map_le (A.act.hom g) (A.hActDim g Unit)
    (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => LocalModels.normalizeTrunc R (x v)) R fun v => LocalModels.boundedBy_rounded_truncation R _)
    (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => LocalModels.normalizeTrunc R (g • x v)) R fun v => LocalModels.boundedBy_rounded_truncation R _) rfl hz p,
    EquivariantModel.smul_eq_actOn, ← MidpointSplitting.truncation_modular_action]
  rfl

end ZetaTheory.TransferCertificate.RenamingEquivariance
