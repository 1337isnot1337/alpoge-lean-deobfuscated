import Notes.SkolemPeriod.Proof
import Statements.SkolemProblemProved
import Lean

namespace SkolemPeriod

open SkolemProblem.Arithmetic.Roth.Subspace

/-- Apply the reading edition of the published theorem. -/
theorem periodic_tail (p : List ℤ × List ℤ) :
    ∃ L B : ℕ, 0 < L ∧ ZerosPeriodicFrom (recSeqList p.1 p.2) L B :=
  zeros_eventually_periodic SkolemProblemProof.published_result p

end SkolemPeriod

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SkolemPeriod.periodOf_pos,
      ``SkolemPeriod.dvd_periodOf,
      ``SkolemPeriod.certified_of_certified,
      ``SkolemPeriod.certified_periodic,
      ``SkolemPeriod.zeros_eventually_periodic_of_zeroSet,
      ``SkolemPeriod.zeros_eventually_periodic,
      ``SkolemPeriod.periodic_tail] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
