import Statements.FourTermEquation
import P.Arithmetic.P.PlaneOcticMainAssembly

/-!
For N ≥ 7 with N ≠ 8, the bound excludes cancelling pairs and allows one zero coordinate.

Source · project-12 · Statements.FourTermEquationProvedA · lines 1–18
-/

namespace ReadingEdition.FourTermEquationAAdapter

open ArithmeticCore.PlaneOctic2 (offLinesProof sourceHeightLe sourceOffLines)
open ArithmeticCore.DiophantineExamples.Field renaming
  primeLogNormSum → sourceCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem sourceCount_eq : @FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm.count = @sourceCount := rfl
theorem sourceHeightLe_eq : @FourTermEquation.Arithmetic.PlaneOctic.HeightLe = @sourceHeightLe := rfl
theorem sourceOffLines_eq : @FourTermEquation.Arithmetic.PlaneOctic.OffLines = @sourceOffLines := rfl

theorem target_eq : FourTermEquation.Bound = (sourceOffLines) := rfl

theorem fourTermBound : FourTermEquation.Bound := Eq.mpr target_eq offLinesProof

end ReadingEdition.FourTermEquationAAdapter
