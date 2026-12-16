/- Reading edition
Combines a holomorphic coordinate hypothesis and an algebraic valuation hypothesis to
produce a weight zero quotient statement by building primitive elements with integral
minimal polynomials.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.A.AdaptedBasisValuations
set_option autoImplicit false

namespace UniformBounds2.AdaptedBasisValuations
open IntermediateField Set

theorem derivationIntegralityExtends_of_etale_adjoin (eta : UniformBounds2.derivationPreservationEtaleAdjoin) (derivation_eq_zero_of_algebraic_image : UniformBounds2.LocalSeparationAndMonogenicity) : UniformBounds2.DerivationIntegralityExtends := by
  intro k K _ _ _ _ fg σ _ _ O u i δ hCoordWeight un hUnits
  obtain ⟨θ, χ, top, hProjection⟩ := (derivation_eq_zero_of_algebraic_image k K fg σ O u i hCoordWeight).2 un
  have : CharZero (adjoin k (range u)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have e := eta (adjoin k (range u)) K O θ χ δ hProjection (by
    rintro _ ⟨a, rfl⟩ o
    exact derivation_mem_of_mem hCoordWeight.2.1 hCoordWeight.2.2 un.1 δ (fun c => hUnits _ (Or.inl ⟨c, rfl⟩) (algebraMap_mem3 hCoordWeight.2.2 c))
      (fun j => hUnits _ (Or.inr ⟨j, rfl⟩) (coord_mem_valuationSubring hCoordWeight.2.1 hCoordWeight.2.2 j)) _ a.2 o)
  rw [top] at e
  exact fun a _ o => e a IntermediateField.mem_top o

end UniformBounds2.AdaptedBasisValuations
