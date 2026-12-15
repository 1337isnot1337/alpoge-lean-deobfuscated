import Notes.SkolemClassIndexCutoff.Proof
import Lean

/-!
The stock receipt compiles and audits the published teaching proofs.
For exact type and definition comparison with the authenticated archive,
use the separate replay described in the guide.
-/

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``SkolemZeroTeaching.existsConjugateNormAtLeastOne,
      ``SkolemZeroTeaching.integerRootAbsLeOfConjugateCoefficientBound,
      ``SkolemZeroTeaching.finitePlaceLeOneOfIntegral,
      ``SkolemZeroTeaching.formHeightLeLogOfPlaceBounds,
      ``SkolemZeroTeaching.formHeightLeLogOfIntegralHouseBound,
      ``SkolemZeroTeaching.entryLeRectangularSum,
      ``SkolemZeroTeaching.allEvaluationsVanishContradictsLateIndex,
      ``SkolemZeroTeaching.nonzeroEvaluationContradictsLateZero,
      ``SkolemZeroTeaching.lateZeroImpossibleForNonemptyGroupedForm] do
    unless (← getConstInfo decl).isTheorem do
      throwError "Expected theorem {decl}"
    let unexpected := (← collectAxioms decl).filter fun name => !allowed.contains name
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {decl}: {unexpected}"
  logInfo "Nine published teaching proofs checked; standard axioms only. Archive parity is a separate replay."
