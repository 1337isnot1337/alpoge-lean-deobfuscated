/- Reading edition
Establishes nonnegativity of the global join defect by summing nonnegative local terms and
assembles bounds for generated submodules from degree, summability, and reduction
hypotheses.
-/

import P.NumberFields.G.GeneratedSubmoduleDefectConditionsPart3

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace SubspaceDefectBounds

private theorem log_prime_mul_defect_nonneg (A : LocalExpansionData) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    0 ≤ Real.log ℓ * A.B.localJoinDefect ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem total_defect_nonneg (A : LocalExpansionData) (U U' : A.M.Sub Unit) : 0 ≤ A.B.joinDefect U U' :=
  tsum_nonneg fun ℓ => log_prime_mul_defect_nonneg A ℓ U U'

end SubspaceDefectBounds

open SubspaceDefectBounds in
theorem join_meet_bounds_of_parts (parts : Box.GeneratedSubmoduleDefectConditions) : SubspaceDefectBounds := by
  obtain ⟨hNonneg, hsum, hReductionBound⟩ := parts
  intro A U U' hU hU'
  have hsup := hNonneg A U U' hU hU'
  have hs := A.score_nonpos_of_limit_norm_zero (A.generated_sup hU hU')
  have hi := A.score_nonpos_of_limit_norm_zero (A.generated_inf hU hU')
  have hBound := total_defect_nonneg A U U'
  refine ⟨⟨fun ℓ => ENNReal.toReal_nonneg, fun s => ?_⟩, by linarith, by linarith, hReductionBound A U U' hU hU'⟩
  have hle : ∑ ℓ ∈ s, Real.log ℓ * A.B.localJoinDefect ℓ U U' ≤ A.B.joinDefect U U' :=
    (hsum A U U' hU hU').sum_le_tsum s fun ℓ _ => log_prime_mul_defect_nonneg A ℓ U U'
  have heq : ∑ ℓ ∈ s, A.B.localJoinDefect ℓ U U' * Real.log (ℓ : ℕ) = ∑ ℓ ∈ s, Real.log ℓ * A.B.localJoinDefect ℓ U U' :=
    Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  rw [heq]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates
