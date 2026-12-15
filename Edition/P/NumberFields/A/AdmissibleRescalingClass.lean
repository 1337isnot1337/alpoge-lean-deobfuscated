/- Reading edition
Introduces a class marking types with an integrality flag for admissible rescalings and
provides an instance on dependent index products using the second component.
-/

import P.NumberFields.L.LiftParameterBookkeeping

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight hasNormalizedWeights)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

class IndexIntegrality (σ : Type) where
  int : σ → Bool

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : IndexIntegrality (IsPlaneNorm dep) := ⟨Prod.snd⟩

end ArithmeticCore.NumberFields.SlopeEstimates
