import Notes.RecurrenceTails.Proof
import Statements.SkolemProblemProved
import Lean

namespace RecurrenceTails

open SkolemProblem.Arithmetic.Roth.Subspace

/-- Apply the reading edition of the published theorem. -/
theorem first_negative
    (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) (hu : IsSimpleRecurrence k H a u) :
    (∀ m, 0 ≤ u m) ∨
      ∃ m, u m < 0 ∧ (∀ j < m, 0 ≤ u j) ∧ m ≤ signsExplicit k H :=
  nonneg_or_first_neg_le SkolemProblemProof.published_result k H a u hu

end RecurrenceTails

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``RecurrenceTails.positivity_of,
      ``RecurrenceTails.nonneg_upTo_iff,
      ``RecurrenceTails.eventually_nonneg_iff,
      ``RecurrenceTails.nonneg_or_first_neg_le,
      ``RecurrenceTails.first_negative] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
