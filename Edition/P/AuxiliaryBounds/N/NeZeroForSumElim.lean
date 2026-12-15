/- Reading edition
Provides the instance that a function on a disjoint sum assembled from two nowhere-zero
natural-valued functions is itself nowhere zero.
-/

module
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

instance neZero_sum_elim {σ σ' : Type} (q : σ → ℕ) (q' : σ' → ℕ) [∀ α, NeZero (q α)] [∀ β, NeZero (q' β)]
    (x : σ ⊕ σ') : NeZero (Sum.elim q q' x) := by
  cases x with
  | inl α => exact inferInstanceAs (NeZero (q α))
  | inr β => exact inferInstanceAs (NeZero (q' β))

end ZeroEstimates
