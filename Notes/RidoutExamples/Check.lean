import Notes.RidoutExamples.Proof
import Statements.EffectiveRidoutProved
import Lean

namespace RidoutExamples

open EffectiveRidout.Arithmetic.Roth

/-- Apply the reading edition of the published theorem. -/
theorem positive_loss {d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, 1 / ((t : ℝ) + 1) < ε ∧
      RidoutBound d ε (ridoutExplicit d t : ℝ) :=
  ridout_eps EffectiveRidout2.published_result hd hε

end RidoutExamples

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``RidoutExamples.ridoutBound_mono,
      ``RidoutExamples.ridout_eps,
      ``RidoutExamples.effective_roth,
      ``RidoutExamples.positive_loss] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
