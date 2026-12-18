/- Reading edition
Defines agreement between paired endpoints on specified initial coordinate ranges and
recovers a proposition from its nonzero indicator.
-/

module
public import Q.AdditionalResults.C.CoordinateDependenceAndCardinalityBounds
public import Mathlib.Data.Nat.Nth

@[expose] public section

namespace FiniteConstructions
open Finset TensorRestrictions
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α V P : Type} [Fintype V]
  {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {en : P → Bool → V} {n n' : P → ℕ}
  {g g' : (V → Λ → W) → E}

lemma of_indicator_ne_zero {p : Prop} (h : (indicator2 p : E) ≠ 0) : p := by by_contra hp; simp [hp] at h

def EndpointsAgreeOnPrefix {k : ℕ} (en : P → Bool → V) (n : P → ℕ) (y : V → P × Fin k → W) : Prop :=
  ∀ p (j : Fin k), j < n p → y (en p false) (p, j) = y (en p true) (p, j)

end
end FiniteConstructions
