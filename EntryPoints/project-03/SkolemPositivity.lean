import Statements.SkolemPositivity
import P.Roth.S.SimpleRecurrenceNonnegativityDeciders
import P.Roth.C.ComputableSimpleRecurrencePositivity

/-!
The proof assembles ten results on recurrence class forms, effective sign thresholds,
and decision procedures for positivity and ultimate positivity. It also shows how the
positivity algorithm for classes of dominant degree zero applies to simple recurrences.

Source · project-03 · Statements.SkolemPositivityProved · lines 1–76
-/

namespace ReadingEdition.SkolemPositivityAdapter

open ArithmeticCore.Roth2.Subspace2 renaming
  IsLinearRecurrence2 → importedIsLinearRecurrence,
  recurrenceCharPoly2 → importedRecurrenceCharPoly,
  torsionBound2 → importedTorsionBound,
  exponentialPolynomialValue → importedExpPolySum,
  skolemResiduePeriod → importedSkolemPeriod,
  forwardDotRecurrenceStep → importedRecurrenceStep,
  forwardListRecurrenceTerm → importedListRecurrence,
  SimpleRecurrenceListInput → importedIsSimpleList,
  simple_list_nonnegativity_decidable → subspaceSimplePositivityProof
open ArithmeticCore.Roth2.Positivity2 (classFormExistenceProof classFormCountProof effectiveSignThresholdProof)
open ArithmeticCore.Roth2.Positivity2 (stableOrOscillatingPositivityProof tamePositivityProof)
open ArithmeticCore.Roth2.Positivity2 (dominantDegreeZeroNonnegativityDeciders simpleListDominantProof)
open ArithmeticCore.Roth2.Positivity2 renaming
  BoundedRecurrenceData → importedIsRecurrence,
  ResidueClassExponentialForm → importedIsClassForm,
  ValidRecurrenceListInput → importedIsRecList,
  dominantModulus2 → importedDominantModulus,
  maximalModulusIndices → importedDominantIndices,
  realDominantPart → importedDominantPart,
  maximalDominantDegree → importedDominantDegree,
  dominantLead2 → importedDominantLead,
  dominantMultiplicitySum → importedDominantCount,
  IsStableClass2 → importedIsStableClass,
  IsOscillatingClass2 → importedIsOscillatingClass,
  IsCriticalClass2 → importedIsCriticalClass,
  IsTameClass2 → importedIsTameClass,
  AllNonemptyClassesSatisfy → importedClassesSatisfy,
  ClassFormExists2 → importedClassFormExists,
  ClassMultiplicityBound → importedClassFormCount,
  StrictDominantSignAgreement → importedSignThresholdWith,
  ComputableSignAgreementThreshold → importedSignThresholdEffective,
  ClassDichotomyWith2 → importedClassDichotomyWith,
  ClassDichotomyEffective2 → importedClassDichotomyEffective,
  PositivityDecisionOn2 → importedPositivityDecisionOn,
  UltimatePositivityDecisionOn2 → importedUltimatePositivityDecisionOn,
  PositivityStableOrOscillating2 → importedPositivityStableOrOscillating,
  DominantDegreeZeroDecisions → importedPositivitySimpleDominant,
  PositivityTame2 → importedPositivityTame,
  NonnegativityUpToOrderFive → importedPositivityOrderFive,
  nonnegativity_up_to_order_five → orderFivePositivityProof,
  simple_nonnegativity_via_class_forms → simplePositivityProof,
  simple_eventual_nonnegativity_decidable → simpleUltimatePositivityProof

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
      (type_of% @dominantDegreeZeroNonnegativityDeciders) ∧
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
    @dominantDegreeZeroNonnegativityDeciders,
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
