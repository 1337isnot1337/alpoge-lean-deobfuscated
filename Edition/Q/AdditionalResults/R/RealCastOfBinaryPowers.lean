/- Reading edition
Identifies the real cast of a natural power of two with the real power having the
corresponding cast exponent.
-/

module
public import Q.AdditionalResults.F.FiniteSummandDecompositionRules

@[expose] public section

namespace TensorRestrictions
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z D : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype D] [Inhabited V] {φ : FiniteTensor K V → ℝ} {u v w : V}

lemma cast_two_pow_eq_real_rpow (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = 2 ^ (k : ℝ) := by simp

end TensorRestrictions
