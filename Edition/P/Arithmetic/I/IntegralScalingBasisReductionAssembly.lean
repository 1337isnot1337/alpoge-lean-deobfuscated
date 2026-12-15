/- Reading edition
Combines seven auxiliary estimates, including monotonicity of successive minima, to derive
basis reduction from integral scaling.
-/

import P.Arithmetic.S.StageChainSmallTangentRelations
import P.Arithmetic.S.SuccessiveMinimaOverNumberFields

namespace ArithmeticCore.FixedDegree2
open NumberField Matrix

theorem assemble_auxiliary_estimates (hD : LocalLatticeDenominatorBound) (hF : integralityImpliesFiniteness)
    (hE : finitenessImpliesMinimaBasis) (hI : archimedeanSizePropertiesStatement) (hM : minimaMonotoneStatement)
    (hA : scalingImpliesMinimaHeightBound) (hP : minimaLogSumBoundStatement) : BasisReductionFromIntegralScaling := by
  intro hB F ι _ _ _ _ s V Φ S hV hΦ
  have hst : isAdmissibleLocalData V Φ S := ⟨hV, hΦ⟩
  obtain ⟨C, hC⟩ := hE (hF hD) F ι s V Φ S hst
  have hpos : ∀ k, 0 < archimedeanSize V (fun i => C i k) := fun k =>
    (hI F ι s V _).2 hV fun h => hC.1 (Matrix.det_eq_zero_of_column_eq_zero k fun i =>
      congrFun h i)
  refine ⟨C, fun k => Real.log (archimedeanSize V (fun i => C i k)), hC.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Real.log_le_log (hpos a) (hM F ι s V Φ C hC hab)
  · intro l k
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have h := (hC.2 k).1 w l
      rw [← Matrix.mul_assoc]
      exact h
    · rw [Real.exp_log (hpos k)]
      exact (hI F ι s V (fun i => C i k)).1 w l
  · intro k
    rw [Real.log_le_iff_le_exp (hpos k)]
    exact hA hB F ι s V Φ S hst C hC k
  · intro j T o o' h₁ h₂
    exact hP F ι s V Φ S hst C hC j T o o' h₁ h₂

end ArithmeticCore.FixedDegree2
