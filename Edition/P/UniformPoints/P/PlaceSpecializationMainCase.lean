/- Reading edition
Proves the specialization statement by splitting on whether the point lies in the linear
fiber, returning it directly or otherwise invoking the saturated lift construction.
-/

import P.UniformPoints.G.GaussValuationsAndChartPlaces
import P.UniformPoints.P.PlaceSpecializationOfPoints
set_option autoImplicit false

namespace UniformPoints2.PlaceSpecialization
theorem place_specialization : UniformPoints2.linearProjectionSpecialization := by
  intro k _ _ _ K ι ν _ _ _ _ ξ a y X hy hi x hx
  by_cases h : ∀ i, ∑ j, a i j * x j = 0
  · exact ⟨x, hx, h, .inl rfl⟩
  obtain ⟨i, p0⟩ := not_forall.1 h
  obtain ⟨E, _, _, hAddLaw, α, v, w, s, q, hv, hw, hs⟩ := exists_common_specialization hy hi (fun P z => hx z) p0
  exact ⟨s, fun P z => val hw P (q P z), hs, .inr ⟨E, _, _, hAddLaw, α, v, w, hv, hw, fun _ _ u P z => val u P (q P z)⟩⟩
end UniformPoints2.PlaceSpecialization
