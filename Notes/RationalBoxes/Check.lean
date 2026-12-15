import Notes.RationalBoxes.Proof
import Statements.FueterPolyaExplicitProved
import Lean

namespace RationalBoxes

/-- Apply the reading edition of the published theorem. -/
theorem polynomial_injection (k : ℕ) :
    Function.Injective
      (fun v : Fin k → ℚ => MvPolynomial.eval v (codePoly admissibleExponent k)) :=
  rational_boxes FueterPolyaExplicit2.published_result k

end RationalBoxes

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``RationalBoxes.admissibleExponent_odd,
      ``RationalBoxes.tower_le_admissibleExponent,
      ``RationalBoxes.map_code,
      ``RationalBoxes.eval_codePoly,
      ``RationalBoxes.pair_injective,
      ``RationalBoxes.code_injective,
      ``RationalBoxes.rational_boxes,
      ``RationalBoxes.polynomial_injection] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
