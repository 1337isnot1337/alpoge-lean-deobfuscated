/- Reading edition
Nonnegative scalar multiplication on the prime core space does not increase distance by
more than the scalar: `dist (c • x) (c • y) ≤ c * dist x y` for `c : ℝ≥0`. This is the
imported metric cone estimate, restated for the core space.
Warning: the namespaces `SieveParams` and `RampTable` state no sieve and no ramp table
in this file.
-/

module
public import P.Zeta.W.WeightedPushedFamilyValuation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.RampTable

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

theorem dist_smul_le_mul_dist {w : ZeroEstimates.Setup2} (P : Nat.Primes) (c : ℝ≥0) (x y : (w.core P).W'.M.F) :
    dist (c • x) (c • y) ≤ c * dist x y := by
  exact (AuxiliaryTheory.MetricCone.dist_smul_smul c x y).le

end ZetaTheory.SieveParams.RampTable
