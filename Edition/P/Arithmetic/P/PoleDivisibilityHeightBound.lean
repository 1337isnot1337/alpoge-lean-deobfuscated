/- Reading edition
Proves that if p divides every negative valuation of x at places not above p, then a local
height contribution of x is at most ht(x)/p plus log p.
-/

module
public import P.Arithmetic.T.TorsionFieldAndDivisibilityStatements
public import P.Consequences.D.DenominatorRadicalHeightBound

@[expose] public section

namespace ArithmeticCore.ExtendedVars.HasNormalizerImage

open ArithmeticResults IsDedekindDomain NumberField Real

theorem local_height_le_of_pole_divisibility : LogRadicalHeightBound := by
  intro F _ _ x p hp hBound
  refine DenominatorRadicalBounds.log_denominator_radical_le x hp.one_lt.le fun w hw hwp => hBound w hwp ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hw
  have h := (ArithmeticCore.ProjectiveVanishingOrders.order_valuation_compat F w x hx).1
  by_contra hneg
  exact (not_le.mpr hw) (h.mpr (not_lt.mp hneg))

end ArithmeticCore.ExtendedVars.HasNormalizerImage
