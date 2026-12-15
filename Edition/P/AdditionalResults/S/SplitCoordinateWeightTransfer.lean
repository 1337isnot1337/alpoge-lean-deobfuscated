/- Reading edition
Transfers a coordinate weight property to coordinates split into a sum of base and fiber
parts, applying the hypothesis to the combined index type.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.A.AdaptedBasisValuations
set_option autoImplicit false

namespace UniformBounds2.AdaptedBasisValuations

theorem split_coordinate_weight (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) : UniformBounds2.adaptedBasisOverFieldTower := by
  intro k Ω R _ _ _ _ _ _ _ _ fg τ κ _ _ _ _ t u O i tt hUnitSpec
  have := (dvr_of_transcendence_center k R fg (τ ⊕ κ) O u i hUnitSpec).1.1
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨s, hs⟩ := not_forall.1 n
  exact exists_adapted_basis_restriction O tt hUnitSpec.1 hUnitSpec.2.1 hUnitSpec.2.2 s hs _ rfl

end UniformBounds2.AdaptedBasisValuations
