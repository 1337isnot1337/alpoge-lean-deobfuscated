/- Reading edition
Converts the polynomial encoding specialized norm factorizations into a multivariate
polynomial with one additional variable for the specialization parameter.
-/

import P.UniformPoints.G.GaussValuationsAndChartPlaces
import P.UniformPoints.N.NormFormsAndPlaceSpecialization
set_option autoImplicit false

namespace UniformPoints2.NormFormSpecialization
theorem sym : UniformPoints2.fiberFactorization := by
  intro k E _ _ _ _ _ _ ψ hψ ν _ α α0
  obtain ⟨P, h⟩ := reduction_main hψ α0
  refine ⟨(MvPolynomial.optionEquivLeft k ν).symm P, fun c => ?_⟩
  obtain ⟨v, t, a, b⟩ := h c
  exact ⟨v, t, (opt c P).trans a, b⟩
end UniformPoints2.NormFormSpecialization
