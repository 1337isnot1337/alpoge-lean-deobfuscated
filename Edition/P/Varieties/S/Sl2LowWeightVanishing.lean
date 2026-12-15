/- Reading edition
Proves that an element commuting with the raising operator of an sl2 triple and having
weight below −m vanishes, using a three term bound for distinct indices.
-/

import P.Varieties.S.Sl2WeightsAndHiggsCurvature
import P.Varieties.S.Sl2NilpotentCommutantVanishing

set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel

theorem sl2LowWeightVanishing : Sl2LowWeightVanishing := fun _ _ _ _ _ _ _ _ s c w => SlTwo.eq_zero_of_sl2_lowWeight s.hBracket2 s.hΛ s.nil c w

end ProjectiveVarieties2.OperatorModel
