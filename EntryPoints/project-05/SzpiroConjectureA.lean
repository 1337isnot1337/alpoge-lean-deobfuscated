import Statements.SzpiroConjecture
import P.M52474
import P.M25538

/-!
The argument identifies the explicit sharp constant by unfolding its formula and
matching the exponential towers. Rewriting the field inequality and its constant then
transfers both the number field bound and the computability of the constant from the
imported results.

Source · project-05 · Statements.SzpiroConjectureProvedA · lines 1–42
-/

namespace ReadingEdition.SzpiroConjectureAAdapter

open w351061 renaming
  w719260 → importedTower
open w387988 renaming
  w601363 → ImportedDivAt,
  w737083 → ImportedIntegralAt,
  w116968 → ImportedIsModelAt,
  w029572 → importedMinDiscOrd,
  v405730 → importedCondExp,
  w072606 → importedLogMinDisc,
  w372971 → importedLogTameCond,
  w865801 → importedSzpiroIndex,
  w155440 → importedSzpiroFieldSharpConst,
  w482761 → ImportedSzpiroFieldSharpWith
open w439130.w363232 renaming
  w221412 → importedSharpConstant
open w439130.w276051.w460399 renaming
  w336477 → importedFieldBounds
open w439130.w276051.w141059 renaming
  w229061 → importedConstantComputable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem SzpiroNumberFieldProof.tower_eq : @SzpiroConjecture.AbcStatement.tower = @importedTower := rfl

-- The local arithmetic predicates and the resulting discriminant and conductor
-- quantities agree definitionally.
theorem SzpiroNumberFieldProof.numberFieldDefinitions_eq :
    @SzpiroConjecture.Corollaries.DivAt = @ImportedDivAt ∧
    @SzpiroConjecture.Corollaries.IntegralAt = @ImportedIntegralAt ∧
    @SzpiroConjecture.Corollaries.IsModelAt = @ImportedIsModelAt ∧
    @SzpiroConjecture.Corollaries.minDiscOrd = @importedMinDiscOrd ∧
    @SzpiroConjecture.Corollaries.condExp = @importedCondExp ∧
    @SzpiroConjecture.Corollaries.logMinDisc = @importedLogMinDisc ∧
    @SzpiroConjecture.Corollaries.logTameCond = @importedLogTameCond ∧
    @SzpiroConjecture.Corollaries.szpiroIndex = @importedSzpiroIndex ∧
    @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @importedSzpiroFieldSharpConst :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SzpiroNumberFieldProof.sharpConstant_eq : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant = @importedSharpConstant := by
  -- Function extensionality reduces equality of the sharp constants to their formulas at
  -- fixed parameters.
  funext d n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant importedSharpConstant
  -- The tower identity resolves the remaining difference between the two explicit
  -- formulas.
  rw [SzpiroNumberFieldProof.tower_eq]

theorem SzpiroNumberFieldProof.szpiroFieldSharpWith_eq : @SzpiroConjecture.Corollaries.SzpiroFieldSharpWith = @ImportedSzpiroFieldSharpWith := rfl

theorem SzpiroNumberFieldProof.szpiroFieldSharpConst_eq : @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @importedSzpiroFieldSharpConst := rfl

theorem SzpiroNumberFieldProof.fieldAndComputabilityStatements_eq :
    SzpiroConjecture.OverField = (type_of% (@importedFieldBounds).1) ∧
    SzpiroConjecture.ConstantComputable = (type_of% @importedConstantComputable) := by
  -- Unfolding both propositions exposes their common dependence on the same explicit
  -- field constant.
  unfold SzpiroConjecture.OverField SzpiroConjecture.ConstantComputable
  -- Rewriting the inequality predicate and both constant functions identifies the two
  -- imported theorem types.
  rw [SzpiroNumberFieldProof.sharpConstant_eq, SzpiroNumberFieldProof.szpiroFieldSharpWith_eq, SzpiroNumberFieldProof.szpiroFieldSharpConst_eq]
  exact ⟨rfl, rfl⟩

theorem SzpiroNumberFieldProof.szpiroOverFieldAndConstantComputable : SzpiroConjecture.OverField ∧ SzpiroConjecture.ConstantComputable :=
  -- The first component of the imported field bounds supplies the desired inequality.
  ⟨SzpiroNumberFieldProof.fieldAndComputabilityStatements_eq.1.mpr (@importedFieldBounds).1,
    -- The separate computability theorem supplies the second conjunct for the same
    -- constant.
    SzpiroNumberFieldProof.fieldAndComputabilityStatements_eq.2.mpr @importedConstantComputable⟩

end ReadingEdition.SzpiroConjectureAAdapter
