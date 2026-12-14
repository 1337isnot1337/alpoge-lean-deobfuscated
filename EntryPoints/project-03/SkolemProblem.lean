import Statements.SkolemProblem
import P.M59839
import P.M72402
import P.M44661
import P.M89629
import P.M76209

/-!
The proof combines decidability and zero set results for linear recurrences with a
computable explicit Skolem bound and an explicit onset of periodicity. It also supplies
a positivity decision procedure and explicit sign thresholds for simple recurrences.

Source · project-03 · Statements.SkolemProblemProved · lines 1–50
-/

namespace ReadingEdition.SkolemProblemAdapter

open w351061 renaming
  w719260 → importedTower
open w439130.v447140.v804606 renaming
  w240287 → importedRecStep,
  w449845 → importedRecSeq,
  w859300 → importedSkolemBound,
  w242764 → importedRecSeqList,
  w903774 → importedSkolemDecidable,
  w328611 → importedSkolemZeroSet,
  w806292 → importedIsLinearRecurrence,
  w643889 → importedRecurrenceCharPoly,
  w019829 → importedIsSimpleRecurrence,
  w026530 → importedTorsionBound,
  w905459 → importedZerosPeriodicFrom,
  w558593 → importedSkolemPeriod,
  w619953 → importedSkolemZerosPeriodic,
  w490258 → importedSkolemExplicit,
  w438141 → importedPositivityThresholdWith,
  w682054 → importedPositivityFiniteWith,
  w867768 → importedRecurrenceStep,
  w875853 → importedListRecurrence,
  w622670 → importedIsSimpleList,
  w494064 → importedSignsExplicit,
  w633003 → skolemDecidabilityProof,
  w094446 → skolemZeroSetProof,
  w433524 → explicitSkolemBoundProof,
  w215774 → skolemBoundComputabilityProof,
  w351699 → simplePositivityDecisionProof,
  w695144 → explicitZeroPeriodicityProof,
  w994191 → explicitPositivityThresholdAndFiniteTestProof

-- Disable smart unfolding locally for the definitional equality check.
set_option smartUnfolding false in
-- Verify that the recurrence constructions, explicit bounds, and associated predicates
-- agree with the imported definitions.
theorem SkolemProblemProof.skolemAndSignDefinitionsAgree :
    @SkolemProblem.AbcStatement.tower = @importedTower ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recStep = @importedRecStep ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeq = @importedRecSeq ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound = @importedSkolemBound ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeqList = @importedRecSeqList ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable = @importedSkolemDecidable ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet = @importedSkolemZeroSet ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsLinearRecurrence = @importedIsLinearRecurrence ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceCharPoly = @importedRecurrenceCharPoly ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleRecurrence = @importedIsSimpleRecurrence ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.torsionBound = @importedTorsionBound ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.ZerosPeriodicFrom = @importedZerosPeriodicFrom ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod = @importedSkolemPeriod ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic = @importedSkolemZerosPeriodic ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit = @importedSkolemExplicit ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith = @importedPositivityThresholdWith ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith = @importedPositivityFiniteWith ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep = @importedRecurrenceStep ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence = @importedListRecurrence ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleList = @importedIsSimpleList ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit = @importedSignsExplicit :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Match the seven public assertions with the types of the imported results.
theorem SkolemProblemProof.statementEqImportedConjunction :
    SkolemProblem.Statement = ((type_of% @skolemDecidabilityProof) ∧
      (type_of% @skolemZeroSetProof) ∧
      (type_of% @explicitSkolemBoundProof) ∧
      (type_of% @skolemBoundComputabilityProof) ∧
      (type_of% @simplePositivityDecisionProof) ∧
      (type_of% @explicitZeroPeriodicityProof) ∧
      (type_of% @explicitPositivityThresholdAndFiniteTestProof)) :=
  rfl

-- Assemble the decidability, bound, periodicity, and positivity results in statement
-- order.
theorem SkolemProblemProof.proveSkolemProblem : SkolemProblem.Statement :=
  ⟨@skolemDecidabilityProof,
    @skolemZeroSetProof,
    @explicitSkolemBoundProof,
    @skolemBoundComputabilityProof,
    @simplePositivityDecisionProof,
    -- Use the explicit Skolem bound as the onset of periodicity for the zero set.
    @explicitZeroPeriodicityProof,
    -- The final conjunct supplies both an eventual positivity threshold and a finite test
    -- for positivity.
    @explicitPositivityThresholdAndFiniteTestProof⟩

end ReadingEdition.SkolemProblemAdapter
