/- Reading edition
Derives a regularity statement on injective derivatives and nonvanishing partial
derivatives of polynomial relations by directly applying the main reduction lemma to the
supplied hypotheses.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.E.EtaleValuationIntegrality
set_option autoImplicit false

namespace UniformBounds2.ArithmeticFrameBounds

theorem derivation_valuation_bound2 : UniformBounds2.derivationPreservationEtaleAdjoin := fun _ _ _ _ _ _ O θ χ δ h hδ a haMem ha => UniformBounds2.EtaleValuationIntegrality.reduction_main O θ χ δ h.1 h.2.1 h.2.2.1 h.2.2.2 hδ a haMem ha

end UniformBounds2.ArithmeticFrameBounds
