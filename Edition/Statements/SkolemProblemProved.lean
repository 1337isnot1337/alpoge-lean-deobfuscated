/- Reading edition
The proof combines decidability and zero set results for linear recurrences with a
computable explicit Skolem bound and an explicit onset of periodicity. It also supplies a
positivity decision procedure and explicit sign thresholds for simple recurrences.
-/

import Statements.SkolemProblem
import P.Roth.C.ComputableSkolemZeroSets
import P.Roth.P.PrimitiveRecursiveExplicitSkolemBound
import P.Roth.E.ExplicitSkolemPeriodicity
import P.Roth.C.ComputableSimpleRecurrencePositivity
import P.Roth.S.SevenfoldPositivityTower

set_option smartUnfolding false in
theorem SkolemProblemProof.definitions_eq :
    @SkolemProblem.AbcStatement.tower = @_root_.StatementData.expTower ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recStep = @_root_.ArithmeticCore.Roth2.Subspace2.recStep2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeq = @_root_.ArithmeticCore.Roth2.Subspace2.recSeq2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound = @_root_.ArithmeticCore.Roth2.Subspace2.SkolemBound2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeqList = @_root_.ArithmeticCore.Roth2.Subspace2.recSeqList2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable = @_root_.ArithmeticCore.Roth2.Subspace2.SkolemDecidable2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet = @_root_.ArithmeticCore.Roth2.Subspace2.SkolemZeroSet2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsLinearRecurrence = @_root_.ArithmeticCore.Roth2.Subspace2.IsLinearRecurrence2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceCharPoly = @_root_.ArithmeticCore.Roth2.Subspace2.recurrenceCharPoly2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleRecurrence = @_root_.ArithmeticCore.Roth2.Subspace2.IsSimpleRecurrence2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.torsionBound = @_root_.ArithmeticCore.Roth2.Subspace2.torsionBound2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.ZerosPeriodicFrom = @_root_.ArithmeticCore.Roth2.Subspace2.ZerosPeriodicFrom2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod = @_root_.ArithmeticCore.Roth2.Subspace2.skolemPeriod2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic = @_root_.ArithmeticCore.Roth2.Subspace2.SkolemZerosPeriodic2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit = @_root_.ArithmeticCore.Roth2.Subspace2.skolemExplicit2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith = @_root_.ArithmeticCore.Roth2.Subspace2.PositivityThresholdWith2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith = @_root_.ArithmeticCore.Roth2.Subspace2.PositivityFiniteWith2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep = @_root_.ArithmeticCore.Roth2.Subspace2.recurrenceStep2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence = @_root_.ArithmeticCore.Roth2.Subspace2.listRecurrence2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleList = @_root_.ArithmeticCore.Roth2.Subspace2.IsSimpleList2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit = @_root_.ArithmeticCore.Roth2.Subspace2.signsExplicit2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SkolemProblemProof.target_matches :
    SkolemProblem.Statement = ((type_of% @ArithmeticCore.Roth2.Subspace2.skolemDecidabilityProof) ∧
      (type_of% @ArithmeticCore.Roth2.Subspace2.skolemZeroSetProof) ∧
      (type_of% @ArithmeticCore.Roth2.Subspace2.explicitSkolemBoundProof) ∧
      (type_of% @ArithmeticCore.Roth2.Subspace2.skolemBoundComputabilityProof) ∧
      (type_of% @ArithmeticCore.Roth2.Subspace2.simplePositivityDecisionProof) ∧
      (type_of% @ArithmeticCore.Roth2.Subspace2.explicitZeroPeriodicityProof) ∧
      (type_of% @ArithmeticCore.Roth2.Subspace2.explicitPositivityThresholdAndFiniteTestProof)) :=
  rfl

theorem SkolemProblemProof.published_result : SkolemProblem.Statement :=
  ⟨@ArithmeticCore.Roth2.Subspace2.skolemDecidabilityProof,
    @ArithmeticCore.Roth2.Subspace2.skolemZeroSetProof,
    @ArithmeticCore.Roth2.Subspace2.explicitSkolemBoundProof,
    @ArithmeticCore.Roth2.Subspace2.skolemBoundComputabilityProof,
    @ArithmeticCore.Roth2.Subspace2.simplePositivityDecisionProof,
    @ArithmeticCore.Roth2.Subspace2.explicitZeroPeriodicityProof,
    @ArithmeticCore.Roth2.Subspace2.explicitPositivityThresholdAndFiniteTestProof⟩
