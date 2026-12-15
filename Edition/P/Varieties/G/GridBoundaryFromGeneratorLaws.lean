/- Reading edition
Derives the grid boundary property from the generator laws for ideals cut out by
polynomial families, applying a reduction step to extract a unit and exponent witness.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
import P.Varieties.G.GenericHilbertFunctionConstancy

set_option autoImplicit false
namespace ProjectiveVarieties2

theorem grid_boundary_of_generator_laws : GeneratorLaws → GridBoundary := fun gb N A E J _ _ _ _ _ _ G d hd => by
  obtain ⟨-, a, -, b⟩ := gb N A J G
  obtain ⟨u, n, u0, h⟩ := GenericHilbertFunction.exists_generic_hilbertFunction (gen G) (a d hd).1
  refine ⟨u, u0, fun L _ φ hφ k => ?_⟩
  rw [(b L φ).1, (b E (algebraMap A E)).1]
  exact (h L φ hφ k).trans (h E (algebraMap A E) ((map_ne_zero_iff _ (IsFractionRing.injective A E)).2 u0) k).symm

end ProjectiveVarieties2
