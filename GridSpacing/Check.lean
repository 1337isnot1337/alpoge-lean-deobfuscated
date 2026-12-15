import GridSpacing.Bounds
import P.Zeta.E.EventualScaleInequalities
import Lean

open GridSpacing ZetaTheory.ParameterEstimates

example : step = logGridSpacing := rfl
example : (type_of% @eventualBounds) = (type_of% @eventually_tangentHeightStep_bounds) := rfl

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms ``eventualBounds
  unless axioms.all (allowed.contains ·) do
    throwError "Unexpected axioms: {axioms}"
  logInfo m!"Checked grid spacing with axioms {axioms}"
