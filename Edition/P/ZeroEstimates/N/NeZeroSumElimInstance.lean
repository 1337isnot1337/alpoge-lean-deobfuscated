/- Reading edition
Provides a NeZero typeclass instance for the pointwise coproduct elimination Sum.elim q q'
on a sum type σ ⊕ σ' when both component natural-number families are nonzero everywhere.
-/

module
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions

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
