/- Reading edition
Computes the squared norm of the fibre interpolation of a shifted family as an explicit
integral of weight sums and limiting densities plus the squared norm of the unshifted
interpolation.
-/

module
public import P.PrimeCoordinates.I.InterpolationFormulaForAdmissibleWeights
public import P.AuxiliaryBounds.P.ProjectiveFibreInterpolationLemmas
public import P.ZeroEstimates.I.IdentityScoreAndLimitSlopeFixedPoints
public import P.AuxiliaryBounds.F.FibreInterpolationOfIndicatorShift
public import P.AuxiliaryBounds.F.FibreInterpolationNormIdentity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace AuxiliaryTheory.PrimeCoordinates.ImportedGap

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M)

theorem fibre_interp_shift_norm_sq (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, isAdmissibleWeight p (d v)) (hc : ∀ v, isAdmissibleWeight p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, isAdmissibleWeight p γ → SlotIndex B γ (y v)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => (ImportedGap.ratio_scalar_descends B (d v) v ⊞₂ ImportedGap.V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * limitDensity N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂B.m +
        norm2 (fibreInterp p N y s) ^ 2 :=
  PerturbedInterpolationNorm.fibreInterp_normSq_eq B N d c hd hc hy s

end ZeroEstimates.Cone
