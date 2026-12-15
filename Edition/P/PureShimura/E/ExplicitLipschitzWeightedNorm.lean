/- Reading edition
States the weighted norm Lipschitz estimate on fixed loci with an explicitly bounded
constant and shows it implies the corresponding existential uniform statement.
-/

import P.PureShimura.M.ModularFormUniformityStatements
import P.SpecialPoints.B.BoundedWitnessBlocksForData
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.W
open Matrix Complex Filter Topology
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)
variable (D : Datum2)
def explicitLipschitzWeightedNorm : Prop := ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 16) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ D : Datum2, D.n ≤ n → ∀ t k f (r : ℝ), hasFamilySizeWithAdvice D t → t * t = 1 → D.IsHolomorphicAtIdentity f → 0 < k → 0 ≤ r →
  (∀ y ∈ IsTrivialOn D t, norm2 D k f y ≤ 1) → ∀ x ∈ IsTrivialOn D t, ∀ y ∈ IsTrivialOn D t, approxClosure D r x y → |norm2 D k f x - norm2 D k f y| ≤ c * k * r
theorem explicitLipschitzWeightedNorm.to_combined_input : explicitLipschitzWeightedNorm  → LipschitzNormBound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance explicitLipschitzWeightedNorm.coe : Coe (explicitLipschitzWeightedNorm ) (LipschitzNormBound ) := ⟨explicitLipschitzWeightedNorm.to_combined_input⟩
end PureShimura2.W
