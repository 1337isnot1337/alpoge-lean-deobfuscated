/- Reading edition
Defines the logarithm of the absolute discriminant and the logarithm of a prime's absolute
norm, and shows both are nonnegative using that the discriminant is a nonzero integer.
-/

import P.AdditionalResults.N.NumberFieldDiscriminantBounds

namespace Computable2

open NumberField IsDedekindDomain Module Real

noncomputable def logAbsDiscr (F : Type) [Field F] [NumberField F] : ℝ := log |(discr F : ℝ)|

noncomputable def logAbsNorm2 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem logAbsDiscr_eq_log_natAbs : logAbsDiscr F = log (discr F).natAbs := by rw [logAbsDiscr, Nat.cast_natAbs, Int.cast_abs]

theorem one_le_natAbs_discr : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)

theorem logAbsDiscr_nonneg : 0 ≤ logAbsDiscr F := logAbsDiscr_eq_log_natAbs (F := F) ▸ log_natCast_nonneg _

theorem primeLogNorm_nonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ logAbsNorm2 v := log_natCast_nonneg _

end Computable2
