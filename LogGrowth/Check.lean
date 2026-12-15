import LogGrowth.Bounds
import P.Zeta.P.PowerBeatsLogEventually
import P.ZeroEstimates.L.LogPowerEventualLinearBound
import Lean

open LogGrowth ZetaTheory.ParameterEstimates ZeroEstimates

example : (type_of% @absorbLogPower) = (type_of% @eventually_mul_rpow_log_pow_le) := rfl
example : (type_of% @absorbLog) = (type_of% @eventually_mul_log_le_rpow) := rfl
example : (type_of% @scaledLogPower) = (type_of% @eventually_mul_log_pow_le_self) := rfl

-- Bounds imports only Mathlib. Check the allowed axioms and the shared proof step.
open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``absorbLogPower, ``absorbLog, ``scaledLogPower] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    if name != ``absorbLogPower then
      let info ← getConstInfo name
      unless info.getUsedConstantsAsSet.contains ``absorbLogPower do
        throwError "{name} does not use the common bound"
    logInfo m!"Checked {name} with axioms {axioms}"
