/- Reading edition
Applies the norm polynomial primitive factorization to prove the descent statement about
coefficient fields and nonvanishing.
-/

import P.UniformPoints.G.GaussValuationsAndChartPlaces
import P.UniformPoints.N.NormPolynomialPrimitiveDescent
set_option autoImplicit false
namespace UniformPoints2.TranscendenceHeights

theorem norm_descent_input : UniformPoints2.normCoeffsAndDegree := by
  intro k K _ _ _ _ fg ι _ _ _ _ τ y h F
  obtain ⟨a1, a2⟩ := norm_poly_primitive_factor fg h F (UniformPoints2.numeral k y F) rfl
  exact ⟨a1, a2.trans ⟨fun ⟨c, c0, P, p, e⟩ => ⟨_, c, c0, P, ⟨p, rfl⟩, e⟩, fun ⟨_, c, c0, P, p, e⟩ => ⟨c, c0, P, p.1, e⟩⟩⟩

end UniformPoints2.TranscendenceHeights
