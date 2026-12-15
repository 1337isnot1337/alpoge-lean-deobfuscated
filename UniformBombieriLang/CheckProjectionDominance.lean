import P.UniformPoints.C.CutOutSetsDescentAndProjection
import UniformBombieriLang.ProjectionDominance
import Lean

/-!
Compare the exact conditional projection theorem. Require the teaching
generic tuple, linear pullback, and common residue-field construction,
and reject delegation to either original proof module.
-/

set_option smartUnfolding false in
example :
    (type_of% @ProjectionDominance.irreducibleImageAndDominance) =
      (type_of% @UniformPoints2.ValuationDerivation.Y.irred_preimage_closure) := rfl

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let teaching := ``ProjectionDominance.irreducibleImageAndDominance
  let reversible := ``UniformPoints2.ValuationDerivation.Y.irred_preimage_closure
  let oldGeneric := ``UniformBounds2.genericPoint4.gen
  unless (← getConstInfo teaching).isTheorem do
    throwError "{teaching} is not a theorem"
  let some reversibleModule := env.getModuleIdxFor? reversible
    | throwError "Could not locate the imported reversible projection module"
  let some oldGenericModule := env.getModuleIdxFor? oldGeneric
    | throwError "Could not locate the imported reversible generic-point module"
  let some ratioModule := env.getModuleIdxFor? ``RatioFieldTransport.existsRatioFieldTransport
    | throwError "Could not locate the ratio-field module"

  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  let mut usedCommonResidue := false
  let mut usedFieldEquiv := false
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let origin := env.getModuleIdxFor? name
      if origin == some reversibleModule || origin == some oldGenericModule then
        throwError "Teaching proof delegates to a reversible proof module: {name}"
      if origin == some ratioModule then
        if privateToUserName name == `RatioFieldTransport.realizeFromResidue then
          usedCommonResidue := true
        if privateToUserName name == `RatioFieldTransport.ratioFieldsEquivalent then
          usedFieldEquiv := true
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  unless usedCommonResidue && usedFieldEquiv &&
      seen.contains ``GenericTupleTeaching.existsTupleWithExactRelations &&
      seen.contains ``LinearPolynomialPullback.existsLinearPullback &&
      seen.contains ``RatioFieldTransport.existsRatioFieldTransport do
    throwError "Missing the generic tuple, linear pullback, common residue field, or field equivalence"

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms teaching
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {teaching}: {extra}"
  logInfo m!"Checked {teaching}: unchanged type, isolated proof, axioms {axioms}"
