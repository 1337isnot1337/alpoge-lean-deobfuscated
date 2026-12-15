/- Reading edition
Uses algebraic logarithmic derivative control to extend valuation subring membership of
logarithmic derivatives from a base field to algebraic elements.
-/

module
public import P.Arithmetic.R.RationalValueReductionStatements

@[expose] public section

namespace ArithmeticCore.Deduction2.RationalValues2

theorem padic_bound_from_log_deriv_control : PadicBoundFromLogDerivativeControl := by
  intro h M _ _ _ O K₀ D hq hD z hz
  obtain ⟨Ξ, hXiSpec, hb⟩ := h M O hq K₀ z hz
  exact (O.valuation_le_one_iff _).1
    (hb False D fun g hg => ⟨(O.valuation_le_one_iff _).2 (hD g (hXiSpec g hg)), False.elim⟩).1

end ArithmeticCore.Deduction2.RationalValues2
