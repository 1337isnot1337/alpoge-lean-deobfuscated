/- Reading edition
Formulates uniform nonzero Witt vanishing with an explicit bound on its parameter and
compares the field constant with the enlarged source constant.
-/

import P.Arithmetic.E.ExplicitPlaneCurveHeightStatements
import P.NumberFields.C.CurveHeightAndGoodReductionStatements

namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberFields Module

def uniformWittVanishing : Prop := ∀ k : ℕ, 5 ≤ k → ∃ B : ℕ, B ≤ k ^ 2 ^ 406 ∧ ∀ (F : Type) [Field F] [NumberField F] (J : ℝ),
  B * sourceFieldTerm F ≤ J → nonzeroWittVanishing F (Fin 5) (Fin 2) 2 1 k B J

theorem field_constant_le_source_constant (F : Type) [Field F] [NumberField F] : fieldConstant2 F ≤ sourceFieldTerm F := by
  have h : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 ^ 55 :=
    le_self_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _)) (pow_ne_zero _ two_ne_zero)
  exact (add_comm _ _).trans_le (add_le_add le_rfl h)

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
