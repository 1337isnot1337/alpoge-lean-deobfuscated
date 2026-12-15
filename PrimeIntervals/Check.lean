import PrimeIntervals.Fourfold
import Lean

open PrimeIntervals ZeroEstimates ZeroEstimates.PrimeLogIntervalBounds

example : (type_of% @eventually_theta_gap) = (type_of% @eventually_le_theta_four_mul_sub) := rfl
example : (type_of% @closedInterval) = (type_of% @self_le_sum_log_primes_four_mul) := rfl

-- Adapted from SkolemPositivity/CheckDecisionsFromClassWindows.lean.
open Lean in
set_option maxHeartbeats 32000000 in
run_cmd do
  let forbidden := [``eventually_le_theta_four_mul_sub, ``self_le_sum_log_primes_four_mul]
  for translated in [``eventually_theta_gap, ``closedInterval] do
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    let axioms ← collectAxioms translated
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {translated}: {axioms}"
    let env ← getEnv
    let mut seen : NameSet := {}
    let mut pending : Array Name := #[translated]
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      unless seen.contains name do
        seen := seen.insert name
        if forbidden.contains name then
          throwError "Translation delegates to {name}"
        if let some info := env.find? name then
          for dependency in info.getUsedConstantsAsSet do
            unless seen.contains dependency do
              pending := pending.push dependency
    unless seen.contains ``self_le_theta_four_mul_sub_theta do
      throwError "Missing explicit theta estimate"
    if translated == ``closedInterval && !seen.contains ``sum_prime_log_Ioc_eq_theta_sub then
      throwError "Missing half-open interval identity"
    logInfo m!"Checked {translated} with axioms {axioms}"
