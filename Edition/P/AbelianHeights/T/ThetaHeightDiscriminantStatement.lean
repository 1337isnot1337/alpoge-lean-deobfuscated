/- Reading edition
Defines the proposed discriminant bound for scaled theta coordinates at sufficiently
divisible levels and proves nonnegativity of the logarithmic absolute discriminant.
-/

import P.AbelianHeights.S.SiegelThetaConstantsAndFrameDeterminants

noncomputable section
namespace ArithmeticCore.AbelianHeights2

open NumberField Height Module

def thetaHeightDiscriminantBound : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      finrank ℚ L = d → isScaledEmbedding i (thetaConstant M τ) y →
        2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C

lemma log_abs_discr_nonneg46 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero L)
  have : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
  rw [← this]
  exact_mod_cast h

end ArithmeticCore.AbelianHeights2

end
