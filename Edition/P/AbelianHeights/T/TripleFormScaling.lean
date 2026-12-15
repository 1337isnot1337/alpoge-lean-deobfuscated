/- Reading edition
Proves that scaling a model by a nonzero constant multiplies its associated top form by
the image of that constant.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem triple_form_smul : tripleFormSmul := by
  intro g L K _ _ _ m c hc
  change ((algebraMap L m.ring c * m.coeff : m.ring) : K) • _ = algebraMap L K c • m.tripleForm
  rw [ImportedTopFormModel.tripleForm, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, mul_smul]
  rfl

end ArithmeticCore.AbelianHeights2
