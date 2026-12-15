/- Reading edition
Derives a uniform bound on the number of elements of bounded logarithmic height in any
number field of a fixed degree.
-/

module
public import P.Arithmetic.H.HeightAndFinitenessInputs
public import P.Vojta.U.UniformCountingByBoundedPolynomials

@[expose] public section

namespace ArithmeticCore.UniformDegreeBound2

open NumberField Module

theorem northcott_finite : BoundedHeightFiniteness2 := by
  intro d J
  obtain ⟨k, hk⟩ := ArithmeticCore.V.Bounded2.uniform_height_count_bound_holds d J
  refine ⟨k, fun F _ _ hF => ?_⟩
  obtain ⟨hfin, hcard⟩ := hk F hF
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast hcard

end ArithmeticCore.UniformDegreeBound2
