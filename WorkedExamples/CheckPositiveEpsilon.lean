import WorkedExamples.PositiveEpsilon
import Statements.AbcInequalityRationalsProved
import Lean

/-! Apply the exponent comparison to the complete renamed proof. -/

theorem RationalAbcReading.ordinary_abc : AuxiliaryTheory.AbcWithArbitraryConstant :=
  RationalAbcReading.ordinary_of_explicit AbcProof.published_result

open Lean in
run_cmd do
  for name in [``RationalAbcReading.ordinary_of_explicit, ``RationalAbcReading.ordinary_abc] do
    let axioms ← collectAxioms name
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
