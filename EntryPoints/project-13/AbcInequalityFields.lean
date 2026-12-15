import Statements.AbcInequalityFields
import P.NumberFields.B.BoundedAbcInequalities
import P.Arithmetic.F.FixedDegreeAbcProofAssembly
import P.Arithmetic.E.ExplicitRelativeHeightBounds
import P.Arithmetic.R.RationalBaseHeightSpecialization

/-!
The public height, radical and inequality definitions agree definitionally with the
imported ones. Applying the imported all-degrees result to its required input and
adjoining the fixed-degree estimate and the bound with explicit degree dependence gives all three
number field abc inequalities.

Source · project-13 · Statements.AbcInequalityFieldsProved · lines 1–27
-/

namespace ReadingEdition.AbcInequalityFieldsAdapter

open StatementData renaming
  ht → importedAbsoluteLogHeight,
  logarithmicRadical2 → importedLogarithmicRadical,
  expTower → importedTower,
  SharpInequalityAt2 → ImportedSharpInequalityAt,
  SharpInequalityAllDegrees2 → ImportedSharpInequalityAllDegrees
open ArithmeticCore.FixedDegree2 (importedSharpFixedDegreeProof)
open ArithmeticCore.FixedDegree2 renaming
  SharpInequalityFixedDegree2 → ImportedSharpInequalityFixedDegree
open ArithmeticCore.NumberFields.Bounded2 renaming
  InequalityFixedDegree2 → ImportedInequalityFixedDegree,
  inequality_fixed_degree → importedFixedDegreeInequalityProof
open ArithmeticCore.UniformExplicitBoundsForm (deriveSharpAllDegrees sharpAllDegreesInput)

-- Checking definitional equality verifies that the height normalization, radical and
-- explicit constants agree.
set_option smartUnfolding false in
theorem AbcNumberFieldsTransfer.abcDefinitionsAgree :
    @AbcInequalityFields.AbcStatement.absoluteLogHeight = @importedAbsoluteLogHeight ∧
    @AbcInequalityFields.AbcStatement.logarithmicRadical = @importedLogarithmicRadical ∧
    @AbcInequalityFields.AbcStatement.tower = @importedTower ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAt = @ImportedSharpInequalityAt ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees = @ImportedSharpInequalityAllDegrees ∧
    @AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree = @ImportedSharpInequalityFixedDegree ∧
    @AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree = @ImportedInequalityFixedDegree :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- The public conjunction reduces to the types of the three imported proof terms.
theorem AbcNumberFieldsTransfer.statementEqImportedInequalities :
    AbcInequalityFields.Statement = ((type_of% (deriveSharpAllDegrees sharpAllDegreesInput)) ∧
      (type_of% importedSharpFixedDegreeProof) ∧
      (type_of% importedFixedDegreeInequalityProof)) :=
  rfl

-- The first component applies the all-degrees derivation to its input, while the
-- next two use the fixed-degree result and the one quantified over all fields.
theorem AbcNumberFieldsTransfer.abcInequalityFieldsProved : AbcInequalityFields.Statement :=
  ⟨(deriveSharpAllDegrees sharpAllDegreesInput),
    importedSharpFixedDegreeProof,
    importedFixedDegreeInequalityProof⟩

end ReadingEdition.AbcInequalityFieldsAdapter
