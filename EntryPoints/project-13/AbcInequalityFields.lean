import Statements.AbcInequalityFields
import P.M30189
import P.M23062
import P.M26645
import P.M79240

/-!
The public height, radical and inequality definitions agree definitionally with the
imported ones. Applying the imported all-degrees result to its required input and
adjoining the two fixed-degree results gives the three asserted number field abc
inequalities.

Source · project-13 · Statements.AbcInequalityFieldsProved · lines 1–27
-/

namespace ReadingEdition.AbcInequalityFieldsAdapter

open w351061 renaming
  ht → importedAbsoluteLogHeight,
  w647290 → importedLogarithmicRadical,
  w719260 → importedTower,
  w725609 → ImportedSharpInequalityAt,
  w247849 → ImportedSharpInequalityAllDegrees
open w439130.w078010 renaming
  w754962 → ImportedSharpInequalityFixedDegree,
  w681638 → importedSharpFixedDegreeProof
open w439130.w906888.v992012 renaming
  w311916 → ImportedInequalityFixedDegree,
  w737428 → importedFixedDegreeInequalityProof
open w439130.v274497 renaming
  w180504 → deriveSharpAllDegrees,
  w290036 → sharpAllDegreesInput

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
-- remaining components use the two fixed-degree theorems directly.
theorem AbcNumberFieldsTransfer.abcInequalityFieldsProved : AbcInequalityFields.Statement :=
  ⟨(deriveSharpAllDegrees sharpAllDegreesInput),
    importedSharpFixedDegreeProof,
    importedFixedDegreeInequalityProof⟩

end ReadingEdition.AbcInequalityFieldsAdapter
