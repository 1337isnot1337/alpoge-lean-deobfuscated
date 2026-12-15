import Notes.SkolemSigns.Proof
import Statements.SkolemPositivityProved
import Lean

namespace SkolemSigns

open SkolemPositivity.Arithmetic.Roth.Subspace SkolemPositivity.Arithmetic.Roth.Positivity

/-- Apply the reading edition of the published theorem. -/
theorem sign_tests :
    ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
      ∀ a init : List ℤ, IsRecList a init → a.length ≤ 5 →
        ((f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m) ∧
        ((f (a, init) = false ∧ g (a, init) = true) ↔
            ({m | listRecurrence a init m < 0}.Finite ∧ ∃ m, listRecurrence a init m < 0)) ∧
        (g (a, init) = false ↔ {m | listRecurrence a init m < 0}.Infinite)) :=
  classification SkolemPositivityProof.published_result

end SkolemSigns

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SkolemSigns.bool_false_iff,
      ``SkolemSigns.eventually_nonneg_iff_finite,
      ``SkolemSigns.classification,
      ``SkolemSigns.sign_tests] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
