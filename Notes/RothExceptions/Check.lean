import Notes.RothExceptions.Bounds
import Statements.EffectiveRothProved
import Lean

/-- For any admissible n the same explicit box contains every exceptional pair. -/
theorem RothExceptions.effective_box {f : Polynomial ℤ} {α ε : ℝ}
    (hf : 2 ≤ f.natDegree) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hα : Polynomial.aeval α f = 0) (hε : 0 < ε)
    {n : ℕ} (hn : 1 / ((n : ℝ) + 1) ≤ ε) :
    RothExceptions.exceptions α ε ⊆ RothExceptions.box f α n :=
  RothExceptions.exceptions_subset_box EffectiveRothProof.published_result hf hirr hα hε hn

/-- Discharge the hypothesis using the verified reading of the effective theorem. -/
theorem RothExceptions.finite_exceptions {f : Polynomial ℤ} {α ε : ℝ}
    (hf : 2 ≤ f.natDegree) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hα : Polynomial.aeval α f = 0) (hε : 0 < ε) :
    (RothExceptions.exceptions α ε).Finite :=
  RothExceptions.finite_of_effective EffectiveRothProof.published_result hf hirr hα hε

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``RothExceptions.denominator_lt, ``RothExceptions.numerator_le,
      ``RothExceptions.exceptions_subset_box, ``RothExceptions.effective_box,
      ``RothExceptions.finite_of_effective, ``RothExceptions.finite_exceptions] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
