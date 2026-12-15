/- Reading edition
Proves the Laurent-lifted complex differential on cochains commutes with the Čech
differential, squares to zero across consecutive steps and is additive.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog

public section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open GradedFreeComplex

theorem complexDiff_compatibility : ComplexDiffCompatibility := by
  intro ι B _ _ C j
  refine ⟨fun c => ?_, fun c => ?_, fun c c' => ?_⟩
  · funext J
    simp only [resolutionDiff, cechDiff, Matrix.mulVec_sum, Matrix.mulVec_smul]
  · funext J
    rw [resolutionDiff, resolutionDiff, Matrix.mulVec_mulVec, ← Matrix.map_mul, C.diff_mul_diff,
      Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
    rfl
  · funext J
    simp only [resolutionDiff, Pi.add_apply, Matrix.mulVec_add]

end ArithmeticCore.AbelianHeights2.AlgebraicTools
