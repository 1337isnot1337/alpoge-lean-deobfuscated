/- Reading edition
Proves that nonnegative scalar multiplication on the prime core space is Lipschitz,
bounding the distance between scaled elements by the scalar times their original distance.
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
