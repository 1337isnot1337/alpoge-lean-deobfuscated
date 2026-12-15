import Lean

/-!
Shared checks for the entropy teaching proofs. Both reversible proof modules are
allowed in the checker (for statement comparison) but not anywhere in a teaching
module's own import closure or a teaching theorem's dependencies.
-/

namespace ErdosSzemerediTeaching.EntropyProofAudit

open Lean Elab Command

private def reversibleProofModules : List Name :=
  [`P.Consequences.E.EntropyLawsAndCouplingMarginals,
   `P.Consequences.C.ConditionalEntropyCrossEntropyBound]

private def standardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def checkStandardAxioms (declaration : Name) : CommandElabM (Array Name) := do
  let axioms ← collectAxioms declaration
  let unexpected := axioms.filter fun axiomName => !(standardAxioms.contains axiomName)
  unless unexpected.isEmpty do
    throwError "Unexpected axioms in {declaration}: {unexpected}"
  return axioms

/-- Block reversible imports even through an intermediary with a hidden body. -/
private def checkImportClosure (env : Environment) (teachingModule : Name) : CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teachingModule]
  while !pending.isEmpty do
    let moduleName := pending.back!
    pending := pending.pop
    unless seen.contains moduleName do
      seen := seen.insert moduleName
      if reversibleProofModules.contains moduleName then
        throwError "Teaching import closure reaches the reversible proof module {moduleName}"
      let some index := env.getModuleIdx? moduleName
        | throwError "Missing teaching import in the loaded environment: {moduleName}"
      let some moduleData := env.header.moduleData[index.toNat]?
        | throwError "Missing import data for {moduleName}"
      for imported in moduleData.imports do
        unless seen.contains imported.module do
          pending := pending.push imported.module

/-- Follow constants in both types and proof terms, including private helpers. -/
private def checkProofDependencies (env : Environment) (teaching : Name) : CommandElabM Unit := do
  let forbiddenIndices := reversibleProofModules.filterMap env.getModuleIdx?
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  while !pending.isEmpty do
    let declaration := pending.back!
    pending := pending.pop
    unless seen.contains declaration do
      seen := seen.insert declaration
      if let some origin := env.getModuleIdxFor? declaration then
        if forbiddenIndices.contains origin then
          throwError "Teaching proof depends on a reversible proof declaration: {declaration}"
      let some info := env.find? declaration
        | throwError "Missing declaration while checking proof dependencies: {declaration}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency

def check (teaching reversible : Name) : CommandElabM Unit := do
  let env ← getEnv
  unless (← getConstInfo teaching).isTheorem && (← getConstInfo reversible).isTheorem do
    throwError "Expected two theorems: {teaching} and {reversible}"
  let some teachingIndex := env.getModuleIdxFor? teaching
    | throwError "Expected a separately imported teaching proof: {teaching}"
  let some reversibleIndex := env.getModuleIdxFor? reversible
    | throwError "Expected a separately imported reversible proof: {reversible}"
  let moduleNames := env.allImportedModuleNames
  let some teachingModule := moduleNames[teachingIndex.toNat]?
    | throwError "Missing origin of the teaching theorem {teaching}"
  let some reversibleModule := moduleNames[reversibleIndex.toNat]?
    | throwError "Missing origin of the reversible theorem {reversible}"
  unless reversibleProofModules.contains reversibleModule do
    throwError "Unexpected origin of the reversible theorem {reversible}: {reversibleModule}"
  checkImportClosure env teachingModule
  checkProofDependencies env teaching
  let axioms ← checkStandardAxioms teaching
  let _ ← checkStandardAxioms reversible
  logInfo m!"Checked {teaching}: isolated proof, axioms {axioms}"

end ErdosSzemerediTeaching.EntropyProofAudit
