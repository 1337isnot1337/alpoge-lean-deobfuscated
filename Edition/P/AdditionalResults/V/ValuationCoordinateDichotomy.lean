/- Reading edition
Establishes a dichotomy between a uniform bound for all elements and the existence of a
coordinate satisfying the distinguished valuation condition.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.D.DerivationValuationDichotomy
set_option autoImplicit false

theorem UniformBounds2.DerivationValuationDichotomy.coordinate_bound_of_frame : UniformBounds2.jacobianBoundOrAdaptedBasis := by
  intro k K _ _ _ _ _ σ _ _ z D hDData O h
  have := h.1
  exact (UniformBounds2.DerivationValuationDichotomy.unbounded_derivation_det_or_exists_transcendenceBasis_uniformizer z D hDData.tb hDData.dual O h.2).imp_left fun q a => (q a).imp fun u e => ⟨e.1, by rw [one_mul, pow_one]; exact e.2⟩
