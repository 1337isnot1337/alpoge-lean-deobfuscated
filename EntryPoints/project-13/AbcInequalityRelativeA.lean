import Statements.AbcInequalityRelative
import P.Arithmetic.F.FixedDegreeAbcProofAssembly

/-!
The relative form is the fixed-degree statement. Transport its proof along the definitional equality.

Source · project-13 · Statements.AbcInequalityRelativeProvedA · lines 1–19
-/

namespace ReadingEdition.AbcInequalityRelativeAAdapter

open ArithmeticCore.FixedDegree2 (fixedDegreeProof sourceAbcRelativeFixedDegree)
open StatementData renaming
  ht → sourceAbsoluteLogHeight,
  logarithmicRadical2 → sourceLogarithmicRadical
open ArithmeticCore.UniformExplicitBoundsForm (sourceRelativeAt)

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem sourceAbsoluteLogHeight_eq : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @sourceAbsoluteLogHeight := rfl
theorem sourceLogarithmicRadical_eq : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @sourceLogarithmicRadical := rfl
theorem sourceRelativeAt_eq : @AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt = @sourceRelativeAt := rfl
theorem sourceAbcRelativeFixedDegree_eq : @AbcInequalityRelative.Arithmetic.FixedDegree.AbcRelativeFixedDegree = @sourceAbcRelativeFixedDegree := rfl

theorem target_eq : AbcInequalityRelative.RelativeForm = (sourceAbcRelativeFixedDegree) := rfl

theorem relativeAbc : AbcInequalityRelative.RelativeForm := Eq.mpr target_eq fixedDegreeProof

end ReadingEdition.AbcInequalityRelativeAAdapter
