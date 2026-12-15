/- Reading edition
Proves that a nonzero indicator value implies its underlying proposition and defines an
endpoint agreement predicate requiring vertex-indexed tables to match across the first
n(p) coordinates at both endpoints of each index p.
-/

module
public import Q.Analytic.F.FiniteDependenceAndCardinalityBounds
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

lemma of_indicator_ne_zero {p : Prop} (h : (indicator2 p : E) ≠ 0) : p := by
  simpa [indicator2] using h

def GroundRelation {k : ℕ} (en : P → Bool → V) (n : P → ℕ) (y : V → P × Fin k → W) : Prop :=
  ∀ p (j : Fin k), j < n p → y (en p false) (p, j) = y (en p true) (p, j)

end
end FiniteConstructions
