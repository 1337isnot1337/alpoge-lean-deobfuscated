import P.Siegel.S.SpecialDefectPrinciple
import ZilberPink.SpecialDefectPrinciple
import Lean

/-!
Compare with project-zilber-pink P.M41482, lines 34–74, and reject
delegation to any declaration in its reversible proof module. The
teaching proof may use the common abstract interface.
-/

set_option smartUnfolding false in
example :
    (type_of% @SpecialDefectTeaching.finiteAtypicalCoverOfFiniteOptimal) =
      (type_of% @Siegel2.F.special_defect_principle) := rfl

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let teaching := ``SpecialDefectTeaching.finiteAtypicalCoverOfFiniteOptimal
  let reversible := ``Siegel2.F.special_defect_principle
  unless (← getConstInfo teaching).isTheorem do
    throwError "{teaching} is not a theorem"
  let some teachingModule := env.getModuleIdxFor? teaching
    | throwError "Could not locate the imported teaching module"
  let some reversibleModule := env.getModuleIdxFor? reversible
    | throwError "Could not locate the imported reversible proof module"
  if teachingModule == reversibleModule then
    throwError "The teaching and reversible modules must be separate"

  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  let mut usedEnlargement := false
  let mut usedSpecialClosure := false
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let origin := env.getModuleIdxFor? name
      if origin == some reversibleModule then
        throwError "Teaching proof depends on the reversible proof module: {name}"
      if origin == some teachingModule then
        if privateToUserName name == `SpecialDefectTeaching.existsOptimalEnlargement then
          usedEnlargement := true
        if privateToUserName name == `SpecialDefectTeaching.optimalOfSmallDefectIsAtypical then
          usedSpecialClosure := true
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  unless usedEnlargement && usedSpecialClosure do
    throwError "Teaching proof did not use both the optimal enlargement and the special-closure argument"

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms teaching
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {teaching}: {extra}"
  logInfo m!"Checked {teaching}: unchanged type, isolated proof, axioms {axioms}"
