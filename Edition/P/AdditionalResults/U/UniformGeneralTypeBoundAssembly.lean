/- Reading edition
Derives a uniform bound for general type fields by applying a common denominator lemma for
algebraic coordinates together with a height comparison maximum over all valuation
subrings.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.R.RootBoundsAndHeightDenominators
set_option autoImplicit false

namespace UniformBounds2.AdaptedBasisValuations

theorem level2 : UniformBounds2.uniformGeneralTypeBound := by
  intro k K _ _ _ _ ι κ _ _ z x a
  refine exists_common_denominator_bound2 (ht z) (fun O => le_max_left _ _) (fun O s m => ?_) a
  obtain ⟨b, rfl⟩ := m
  exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ b))

end UniformBounds2.AdaptedBasisValuations
