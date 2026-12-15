/- Reading edition
Combines the initial frame construction with the curve hypotheses to obtain a number field
carrying a frame for every eligible prime p ≥ 1000.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
import P.Consequences.N.NonCMExcludesExceptionalJInvariants
import P.Consequences.N.NumberFieldFrameExistence
import P.Consequences.F.FrameConstructionFromCartanNormalizer

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem exists_frame_of_cartan_hypotheses : frameExistence := by
  intro F _ _ W p _ _ h
  obtain ⟨hΔ, hCurveCondition, -, hN⟩ := h
  obtain ⟨L, _, _, ⟨f⟩⟩ := exists_number_field_frame W p hΔ
  exact ⟨L, inferInstance, inferInstance,
    f.nonempty_frame_of_cartan ⟨j_inv_ne_zero_of_no_cm hΔ hCurveCondition, j_inv_ne_1728_of_no_cm hΔ hCurveCondition⟩ hN⟩

end ArithmeticResults.DegreeTheory
