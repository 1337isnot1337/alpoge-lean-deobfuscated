import Statements.SkolemPositivity
import P.M30657
import P.M89629

/-!
The proof assembles ten results on recurrence class forms, effective sign thresholds,
and decision procedures for positivity and ultimate positivity. It also shows how the
positivity algorithm for classes of dominant degree zero applies to simple recurrences.

Source · project-03 · Statements.SkolemPositivityProved · lines 1–76
-/

namespace ReadingEdition.SkolemPositivityAdapter

open w439130.v447140.v804606 renaming
  w806292 → importedIsLinearRecurrence,
  w643889 → importedRecurrenceCharPoly,
  w026530 → importedTorsionBound,
  w321188 → importedExpPolySum,
  w558593 → importedSkolemPeriod,
  w867768 → importedRecurrenceStep,
  w875853 → importedListRecurrence,
  w622670 → importedIsSimpleList,
  w351699 → subspaceSimplePositivityProof
open w439130.v447140.v204334 renaming
  w733343 → importedIsRecurrence,
  w467722 → importedIsClassForm,
  w820725 → importedIsRecList,
  w966123 → importedDominantModulus,
  w141269 → importedDominantIndices,
  w035868 → importedDominantPart,
  w146320 → importedDominantDegree,
  w570454 → importedDominantLead,
  w612299 → importedDominantCount,
  w389237 → importedIsStableClass,
  w643925 → importedIsOscillatingClass,
  w940569 → importedIsCriticalClass,
  w800532 → importedIsTameClass,
  w368302 → importedClassesSatisfy,
  w609207 → importedClassFormExists,
  w354126 → importedClassFormCount,
  w691623 → importedSignThresholdWith,
  w276568 → importedSignThresholdEffective,
  w604360 → importedClassDichotomyWith,
  w081435 → importedClassDichotomyEffective,
  w155325 → importedPositivityDecisionOn,
  w782307 → importedUltimatePositivityDecisionOn,
  w572746 → importedPositivityStableOrOscillating,
  w762158 → importedPositivitySimpleDominant,
  w647727 → importedPositivityTame,
  w295832 → importedPositivityOrderFive,
  w511258 → classFormExistenceProof,
  w571790 → classFormCountProof,
  w495561 → effectiveSignThresholdProof,
  w704277 → stableOrOscillatingPositivityProof,
  w927664 → tamePositivityProof,
  w295491 → simpleDominantPositivityProof,
  w237079 → orderFivePositivityProof,
  w890083 → simpleListDominantProof,
  w250215 → simplePositivityProof,
  w232450 → simpleUltimatePositivityProof

-- Check that the public recurrence and positivity definitions coincide definitionally
-- with their imported counterparts.
theorem SkolemPositivityProof.recurrenceAndPositivityDefinitionsAgree :
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsLinearRecurrence = @importedIsLinearRecurrence ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly = @importedRecurrenceCharPoly ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.torsionBound = @importedTorsionBound ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.expPolySum = @importedExpPolySum ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod = @importedSkolemPeriod ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceStep = @importedRecurrenceStep ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.listRecurrence = @importedListRecurrence ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsSimpleList = @importedIsSimpleList ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecurrence = @importedIsRecurrence ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsClassForm = @importedIsClassForm ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecList = @importedIsRecList ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantModulus = @importedDominantModulus ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantIndices = @importedDominantIndices ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantPart = @importedDominantPart ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantDegree = @importedDominantDegree ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantLead = @importedDominantLead ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantCount = @importedDominantCount ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass = @importedIsStableClass ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass = @importedIsOscillatingClass ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsCriticalClass = @importedIsCriticalClass ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsTameClass = @importedIsTameClass ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassesSatisfy = @importedClassesSatisfy ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists = @importedClassFormExists ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount = @importedClassFormCount ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith = @importedSignThresholdWith ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdEffective = @importedSignThresholdEffective ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith = @importedClassDichotomyWith ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyEffective = @importedClassDichotomyEffective ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityDecisionOn = @importedPositivityDecisionOn ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.UltimatePositivityDecisionOn = @importedUltimatePositivityDecisionOn ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityStableOrOscillating = @importedPositivityStableOrOscillating ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant = @importedPositivitySimpleDominant ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityTame = @importedPositivityTame ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityOrderFive = @importedPositivityOrderFive :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Identify the ten public conjuncts with the types of the imported proofs in the
-- required order.
theorem SkolemPositivityProof.statementEqImportedConjunction :
    SkolemPositivity.Statement = ((type_of% @classFormExistenceProof) ∧
      (type_of% @classFormCountProof) ∧
      (type_of% @effectiveSignThresholdProof) ∧
      (type_of% @stableOrOscillatingPositivityProof) ∧
      (type_of% @tamePositivityProof) ∧
      (type_of% @simpleDominantPositivityProof) ∧
      (type_of% @orderFivePositivityProof) ∧
      (type_of% @simpleListDominantProof) ∧
      (type_of% @simplePositivityProof) ∧
      (type_of% @simpleUltimatePositivityProof)) :=
  rfl

-- Supply each imported proof directly to its corresponding conjunct.
theorem SkolemPositivityProof.proveSkolemPositivity : SkolemPositivity.Statement :=
  ⟨@classFormExistenceProof,
    @classFormCountProof,
    @effectiveSignThresholdProof,
    @stableOrOscillatingPositivityProof,
    @tamePositivityProof,
    @simpleDominantPositivityProof,
    @orderFivePositivityProof,
    @simpleListDominantProof,
    @simplePositivityProof,
    @simpleUltimatePositivityProof⟩

-- Identify the simple positivity proposition with the conclusion of the separate
-- subspace result.
theorem SkolemPositivityProof.row :
    SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple =
      (type_of% @subspaceSimplePositivityProof) :=
  rfl

-- Restrict the decision procedure for dominant degree zero to simple recurrence lists.
theorem SkolemPositivityProof.implies (h : SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant)
    (b : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant) :
    type_of% @subspaceSimplePositivityProof :=
  -- Extract the computable positivity algorithm from the first conjunct and retain its
  -- computability proof.
  SkolemPositivityProof.row.mp (Exists.elim h.1 fun f hf =>
    -- The simple list hypothesis supplies both recurrence validity and the required
    -- condition on every class.
    ⟨f, hf.1, fun a init hs => hf.2 a init (b a init hs).1 (b a init hs).2⟩)

end ReadingEdition.SkolemPositivityAdapter
