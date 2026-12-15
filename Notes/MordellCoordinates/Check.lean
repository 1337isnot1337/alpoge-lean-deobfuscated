import Notes.MordellCoordinates.Proof
import Statements.EffectiveMordellSharpProvedA
import Lean.Util.CollectAxioms

namespace MordellCoordinates

open Polynomial EffectiveMordellSharp

variable (K : Type) [Field K] [NumberField K]

theorem smoothPlaneRatios {N : ℕ} (hN : 4 ≤ N) {G : MvPolynomial (Fin 3) K}
    (smooth : Arithmetic.D.Smooth N G) (i j : Fin 3) :
    {r : K | ∃ P : Fin 3 → K, MvPolynomial.eval P G = 0 ∧ P i ≠ 0 ∧ P j / P i = r}.Finite :=
  finiteRatios K Applications5.published_result hN smooth i j

theorem hyperellipticPoints (f : K[X]) (hf : Squarefree f) (degree : 5 ≤ f.natDegree) :
    {P : K × K | P.2 ^ 2 = f.eval P.1}.Finite :=
  finitePoints K Applications5.published_result f hf degree

end MordellCoordinates

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``MordellCoordinates.finiteHeight, ``MordellCoordinates.finiteRatios,
      ``MordellCoordinates.degreeCondition, ``MordellCoordinates.finiteAbscissas,
      ``MordellCoordinates.finitePoints, ``MordellCoordinates.smoothPlaneRatios,
      ``MordellCoordinates.hyperellipticPoints] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
