import P.ZeroEstimates.H.HolomorphicPrimitiveOnRightHalfPlane
import RightHalfPlanePrimitive
import Lean

/-! Compare every declaration of project-zeros P.M53963 with its reversible Edition version. -/

open ERHPrimitiveTeaching

set_option smartUnfolding false in
example : (type_of% @realTangentDiskSubsetHalfPlane) =
    (type_of% @ZeroEstimates.ball_real_subset_halfPlane) := rfl

set_option smartUnfolding false in
example : (type_of% @halfPlanePointInTangentDisk) =
    (type_of% @ZeroEstimates.mem_ball_real_of_lt_re) := rfl

set_option smartUnfolding false in
example : (type_of% @existsPrimitiveOnRightHalfPlane) =
    (type_of% @ZeroEstimates.exists_primitive_on_halfPlane) := rfl

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let pairs := [
    (``realTangentDiskSubsetHalfPlane, ``ZeroEstimates.ball_real_subset_halfPlane),
    (``halfPlanePointInTangentDisk, ``ZeroEstimates.mem_ball_real_of_lt_re),
    (``existsPrimitiveOnRightHalfPlane, ``ZeroEstimates.exists_primitive_on_halfPlane)]
  for (translated, source) in pairs do
    for decl in [translated, source] do
      let axs ← collectAxioms decl
      unless axs.size == allowed.length && axs.all allowed.contains do
        throwError "Unexpected axioms in {decl}: {axs}"
    logInfo m!"Checked {translated} against {source}, with axioms {allowed}"
  -- Follow every local dependency, including private helpers and generated proofs.
  let env ← getEnv
  let some teachingIdx := env.getModuleIdx? `RightHalfPlanePrimitive
    | throwError "Teaching module not loaded"
  let some sourceIdx := env.getModuleIdx? `P.ZeroEstimates.H.HolomorphicPrimitiveOnRightHalfPlane
    | throwError "Edition source module not loaded"
  let mut pending := pairs.map Prod.fst
  let mut checked : NameSet := {}
  while let decl :: rest := pending do
    pending := rest
    unless checked.contains decl do
      checked := checked.insert decl
      let some info := env.find? decl | throwError "Missing teaching dependency {decl}"
      if info.value? (allowOpaque := true) |>.isNone then
        throwError "Teaching dependency {decl} has no proof value to audit"
      for dep in info.getUsedConstantsAsSet do
        if let some origin := env.getModuleIdxFor? dep then
          if origin == sourceIdx then
            throwError "Teaching proof {decl} uses Edition source declaration {dep}"
          if origin == teachingIdx then
            pending := dep :: pending
  let helperNames := checked.foldl (fun names decl => names.insert (privateToUserName decl))
    ({} : NameSet)
  for helper in [`ERHPrimitiveTeaching.integrableOnRealSegment,
      `ERHPrimitiveTeaching.wedgeIntegralFromRealBasepoint] do
    unless helperNames.contains helper do
      throwError "Expected private helper was not audited: {helper}"
  logInfo "Teaching declarations and their private helpers do not call the Edition source."
