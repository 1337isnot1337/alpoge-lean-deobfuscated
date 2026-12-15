/- Reading edition
Extracts the operator inequality and invariance under integral changes of basis from the
hypotheses on an arithmetic model.
-/

import P.NumberFields.I.IntegralBasisChangeOperatorLemmasPart2
import P.NumberFields.I.IntegralBasisChangeLocalStabilityPart2

namespace ArithmeticCore.NumberFields

theorem integral_basis_change_laws : IntegralBasisChangeLaws := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.op_rel_le ℓ t X Y, fun ℓ _ _ _ t t' S n hS hn => h.integral_basis_change_invariance ℓ t t' S n hS hn,
    fun ℓ y hy => h.isStable_nu ℓ y hy⟩

end ArithmeticCore.NumberFields
