import SzpiroRationals
import Statements.AbcInequalityRationalsProved
import Lean

/-!
# Apply the published abc theorem to the minimal-model bound

The published inequality supplies the entire family of constants. Choosing
`n ≥ 5` gives `1 / (n + 1) ≤ 1 / 6 < 1 / 5`, as required by the last step
of the arithmetic argument. This step does not compare the radical to a conductor.
-/

namespace SzpiroRationals

-- The two formulations use the same tower and radical, even down to the inputs.
example : AbcInequalityRationals.Statement = RationalAbcReading.AbcInequality := rfl

/-- The invariant bound at each explicit exponent, with the abc hypothesis discharged. -/
theorem explicitInvariantPowerBound (n : ℕ) (hn : 5 ≤ n) :
    ExplicitInvariantPowerBound (1 / (n + 1)) (RationalAbcReading.tower 3 (12 * n + 90) : ℕ) :=
  explicitInvariantPowerBound_of_abcInequality AbcProof.published_result n hn

open Lean in
run_cmd do
  for name in [``explicitInvariantPowerBound_of_abcInequality, ``explicitInvariantPowerBound] do
    let axioms ← collectAxioms name
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"

end SzpiroRationals
