/- Reading edition
Shows that scaling the sum of a constant family and a scaled family by c is controlled
with zero error by the corresponding sum with rescaled coefficients a' = ca and b' = cb.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BandUpperComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter ZetaTheory.BlockIndex3

open Classical

variable {w : ZeroEstimates.Setup2}

theorem smul_const_add_controlled {Γ : Type} [Fintype Γ] (c a b a' b' : ℝ≥0) (ha : c * a = a') (hb : c * b = b')
    (z : StructuralData w Γ) :
    ControlledApprox (StructuralData.smul c (TransferCertificate.add (StructuralData.scaledPartitionFamily a) (StructuralData.smul b z))) (TransferCertificate.add (StructuralData.scaledPartitionFamily a') (StructuralData.smul b' z)) 0 := by
  intro X _
  subst ha hb
  simp only [StructuralData.smul, TransferCertificate.add, StructuralData.addFamily, StructuralData.scaledPartitionFamily]
  rw [MetricCone.smul_box, smul_smul, smul_smul, dist_self]

end ZetaTheory.DefectVanishesOn.BandUpperComparison
