import Statements.SkolemProblem
import P.Roth.C.ComputableSkolemZeroSets
import P.Roth.P.PrimitiveRecursiveExplicitSkolemBound
import P.Roth.E.ExplicitSkolemPeriodicity
import P.Roth.C.ComputableSimpleRecurrencePositivity
import P.Roth.S.SevenfoldPositivityTower

/-!
The proof combines decidability and zero set results for linear recurrences with a
computable explicit Skolem bound and an explicit onset of periodicity. It also supplies
a positivity decision procedure and explicit sign thresholds for simple recurrences.

Source · project-03 · Statements.SkolemProblemProved · lines 1–50
-/

namespace ReadingEdition.SkolemProblemAdapter

open StatementData renaming
  expTower → importedTower
open ArithmeticCore.Roth2.Subspace2 renaming
  reverseStateRecurrenceStep → importedRecStep,
  reverseStateRecurrenceTerm → importedRecSeq,
  FirstZeroWithinBound → importedSkolemBound,
  paddedSkolemSequence → importedRecSeqList,
  SkolemZeroExistenceDecidable → importedSkolemDecidable,
  ComputableSkolemZeroDescription → importedSkolemZeroSet,
  IsLinearRecurrence2 → importedIsLinearRecurrence,
  recurrenceCharPoly2 → importedRecurrenceCharPoly,
  IsSimpleRecurrence2 → importedIsSimpleRecurrence,
  torsionBound2 → importedTorsionBound,
  ZerosPeriodicStrictlyAfter → importedZerosPeriodicFrom,
  skolemResiduePeriod → importedSkolemPeriod,
  UniformZeroPeriodicity → importedSkolemZerosPeriodic,
  explicitSkolemSearchBound → importedSkolemExplicit,
  EventualNonnegativityCutoff → importedPositivityThresholdWith,
  FiniteNonnegativityTest → importedPositivityFiniteWith,
  forwardDotRecurrenceStep → importedRecurrenceStep,
  forwardListRecurrenceTerm → importedListRecurrence,
  SimpleRecurrenceListInput → importedIsSimpleList,
  sevenfoldSignBound → importedSignsExplicit,
  skolem_zero_existence_decidable → skolemDecidabilityProof,
  skolem_zero_description_computable → skolemZeroSetProof,
  first_zero_within_explicit_bound → explicitSkolemBoundProof,
  explicit_skolem_bound_computable → skolemBoundComputabilityProof,
  simple_list_nonnegativity_decidable → simplePositivityDecisionProof,
  zeros_periodic_after_explicit_bound → explicitZeroPeriodicityProof,
  sevenfold_bound_for_both_sign_tests → explicitPositivityThresholdAndFiniteTestProof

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
