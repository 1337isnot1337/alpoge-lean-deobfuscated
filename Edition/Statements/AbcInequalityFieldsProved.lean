/- Reading edition
The public height, radical and inequality definitions agree definitionally with the
imported ones. Applying the imported all-degrees result to its required input and
adjoining the two fixed-degree results gives the three asserted number field abc
inequalities.
-/

import Statements.AbcInequalityFields
import P.NumberFields.B.BoundedAbcInequalities
import P.Arithmetic.F.FixedDegreeAbcProofAssembly
import P.Arithmetic.E.ExplicitRelativeHeightBounds
import P.Arithmetic.R.RationalBaseHeightSpecialization

set_option smartUnfolding false in
theorem NumberFieldAbcProof.definitions_eq :
    @AbcInequalityFields.AbcStatement.absoluteLogHeight = @_root_.StatementData.ht ∧
    @AbcInequalityFields.AbcStatement.logarithmicRadical = @_root_.StatementData.logarithmicRadical2 ∧
    @AbcInequalityFields.AbcStatement.tower = @_root_.StatementData.expTower ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAt = @_root_.StatementData.SharpInequalityAt2 ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees = @_root_.StatementData.SharpInequalityAllDegrees2 ∧
    @AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree = @_root_.ArithmeticCore.FixedDegree2.SharpInequalityFixedDegree2 ∧
    @AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree = @_root_.ArithmeticCore.NumberFields.Bounded2.InequalityFixedDegree2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem NumberFieldAbcProof.target_matches :
    AbcInequalityFields.Statement = ((type_of% (ArithmeticCore.UniformExplicitBoundsForm.deriveSharpAllDegrees ArithmeticCore.UniformExplicitBoundsForm.sharpAllDegreesInput)) ∧
      (type_of% ArithmeticCore.FixedDegree2.importedSharpFixedDegreeProof) ∧
      (type_of% ArithmeticCore.NumberFields.Bounded2.inequality_fixed_degree)) :=
  rfl

theorem NumberFieldAbcProof.published_result : AbcInequalityFields.Statement :=
  ⟨(ArithmeticCore.UniformExplicitBoundsForm.deriveSharpAllDegrees ArithmeticCore.UniformExplicitBoundsForm.sharpAllDegreesInput),
    ArithmeticCore.FixedDegree2.importedSharpFixedDegreeProof,
    ArithmeticCore.NumberFields.Bounded2.inequality_fixed_degree⟩
