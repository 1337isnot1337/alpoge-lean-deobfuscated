import P.Arithmetic.A.AckermannHeightBoundThreeTerms
import FourTermEquation.SplitZeroSum
import Lean

/-!
Compare directly with the checked-in Edition declarations for P.M08018:122–136
and P.M68112:21–22, rather than recopying either statement.
-/

set_option smartUnfolding false in
example {R : Type} [AddCommGroup R] :
    @FourTermTeaching.NondegenerateFourTermSum R _ =
      @ArithmeticCore.DiophantineExamples.NondegenerateZeroSum R _ := rfl

set_option smartUnfolding false in
example :
    (type_of% @FourTermTeaching.splitOneTermIntoTwo) =
      (type_of% @ArithmeticCore.PlaneOctic2.off_lines_bound_of_four_nonzero_terms.three_term_property) :=
  rfl

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [``FourTermTeaching.splitOneTermIntoTwo,
    ``ArithmeticCore.PlaneOctic2.off_lines_bound_of_four_nonzero_terms.three_term_property]
  for declaration in declarations do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter fun axiomName => !(allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"
    logInfo m!"Checked {declaration}; axioms: {axioms}"

  let original := ``ArithmeticCore.PlaneOctic2.off_lines_bound_of_four_nonzero_terms.three_term_property
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[``FourTermTeaching.splitOneTermIntoTwo]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if name == original then
        throwError "Teaching proof delegates to the original declaration: {name}"
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  logInfo "The exact predicate and theorem type match; no archived proof dependency."
