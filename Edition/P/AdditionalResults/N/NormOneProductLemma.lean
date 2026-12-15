/- Reading edition
Shows that if two elements have norm at most one and their product has norm exactly one,
then the first factor has norm exactly one.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import Mathlib

set_option linter.unusedSectionVars false
namespace AbelianVarietyArithmetic

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]
namespace NormOneLemmas

omit [IsUltrametricDist Ω] in
theorem norm_eq_one_of_mul_eq_one_left {p q : Ω} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (h : ‖p * q‖ = 1) : ‖p‖ = 1 := by
  rw [norm_mul] at h
  have := norm_nonneg p
  have := norm_nonneg q
  nlinarith

end NormOneLemmas

open NormOneLemmas
end AbelianVarietyArithmetic
