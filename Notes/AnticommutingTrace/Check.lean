import Notes.AnticommutingTrace.Proof
import P.AdditionalResults.A.AnticommutingMatrixTraceZero
import Lean.Util.CollectAxioms

universe u v

-- Project 04 · P.M35388 · lines 8–22
example : (type_of% @AnticommutingTrace.trace_eq_zero_of_anticommute.{u, v}) =
    (type_of% @Matrix.trace_eq_zero_of_anticommute.{u, v}) := rfl

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``AnticommutingTrace.trace_mul_mul_inv,
      ``AnticommutingTrace.trace_conj,
      ``AnticommutingTrace.two_mul_trace_eq_zero,
      ``AnticommutingTrace.trace_eq_zero_of_anticommute,
      ``Matrix.trace_eq_zero_of_anticommute] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
