import P.Arithmetic.Q.QuadraticSectorPackingClassification
import PolynomialValues.QuadraticSectorRays
import Lean

/-!
# Exact replay of the three quadratic-sector ray lemmas

The original declarations are private in the reversible Edition module.
The checker uses their actual kernel names without changing their visibility
or copying their statements. The absence of a `module` header is deliberate:
Lean loads the full imported proof bodies for the dependency walk.
-/

namespace QuadraticSectorRaysReplay

open Lean PolynomialValuesTeaching

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- Every imported dependency is indexed before its dependent. We only need
to inspect declarations at or after the source's index, not Mathlib. -/
private partial def sourcePath (env : Environment) (source : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let owner := env.getModuleIdxFor? declaration
    let path := declaration :: parents
    if owner.any (fun idx => idx.toNat == source.toNat) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < source.toNat)) then
      return ← sourcePath env source rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    sourcePath env source (next ++ rest) (seen.insert declaration)

set_option maxHeartbeats 8000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let sourceModule := `P.Arithmetic.Q.QuadraticSectorPackingClassification
  let teachingModule := `PolynomialValues.QuadraticSectorRays
  let some sourceIndex := env.getModuleIdx? sourceModule
    | throwError "Missing the reversible P.M60291 module"
  let some teachingIndex := env.getModuleIdx? teachingModule
    | throwError "Missing the quadratic sector rays teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the reversible source before the teaching module for this audit"
  let sourceNamespace := `ArithmeticCore.Deduction2.sourceSectorPacking
  let comparisons : List (Name × Name) := [
    -- Project 07 · P.M60291 · lines 10–20 · w369867
    (``firstDegreeLeOneWithSecondSquare, `degree_first_le_one_of_square_second),
    -- Project 07 · P.M60291 · lines 22–36 · w878715
    (``linearRaysOfSmallFirstDegree, `line_family_of_degree_first_le_one),
    -- Project 07 · P.M60291 · lines 38–73 · w867440
    (``linearRaysOfNegativeUpperEdge, `line_family_of_sign_change)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (teaching, readingName) in comparisons do
    let reading := mkPrivateNameCore sourceModule (sourceNamespace ++ readingName)
    unless (env.getModuleIdxFor? teaching).any (fun idx => idx.toNat == teachingIndex.toNat) do
      throwError "{teaching} is not declared in {teachingModule}"
    unless (env.getModuleIdxFor? reading).any (fun idx => idx.toNat == sourceIndex.toNat) do
      throwError "{reading} is not declared in {sourceModule}"
    let some (.thmInfo adapted) := env.checked.get.find? teaching
      | throwError "Missing teaching theorem proof body: {teaching}"
    let some (.thmInfo original) := env.checked.get.find? reading
      | throwError "Missing original theorem proof body: {reading}"
    -- This compares kernel expressions up to binder names, without unfolding
    -- definitions or changing implicit arguments.
    unless adapted.levelParams == original.levelParams &&
        adapted.type.eqv original.type && binderModes adapted.type == binderModes original.type do
      throwError "The original and teaching types differ for {teaching}"
    for declaration in [teaching, reading] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"
      logInfo m!"Checked {declaration}; axioms: {axioms}"
  let roots := comparisons.map (fun (teaching, _) => (teaching, []))
  match sourcePath env sourceIndex roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "A teaching proof uses an original P.M60291 declaration: {path}"
  | .ok none => logInfo "Three original types match; no teaching proof depends on P.M60291."

end QuadraticSectorRaysReplay
