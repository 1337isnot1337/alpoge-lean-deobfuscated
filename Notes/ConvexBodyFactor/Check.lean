import Notes.ConvexBodyFactor.Proof
import P.NumberFields.C.ConvexBodyFactorEstimate
import Lean

open ArithmeticCore.NumberFields NumberField Module

namespace ConvexBodyFactor

universe u

-- Project 01 · P.M27503 · lines 9–36
theorem source : type_of% @convex_body_factor_sq_lt_pow.{u} := by
  intro F _ _
  have hd : 0 < finrank ℚ F := finrank_pos
  exact (factor_le F).trans_lt
    (pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne')

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``convex_body_factor_sq_lt_pow, ``factor_le, ``rational, ``volume_bound, ``source] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for name in [``source, ``volume_bound] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    unless deps.contains ``factor_le do throwError "Missing factor estimate in {name}"
    if deps.contains ``convex_body_factor_sq_lt_pow then
      throwError "{name} relies on the source proof"

end ConvexBodyFactor
