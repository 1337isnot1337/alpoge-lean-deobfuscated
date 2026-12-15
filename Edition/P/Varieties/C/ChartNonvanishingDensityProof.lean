/- Reading edition
Proves density of points where chart functions do not vanish, using finite type of the
coordinate algebra and regularity whenever a difference of chart expressions vanishes.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.D.DiscriminantComplementConnectivity

open MvPolynomial

namespace ProjectiveVarieties2

theorem chart_nonvanishing_density_holds : DirectionsIncluded → chartNonvanishingDensity := by
  intro _ k E _ _ _ _ p m A τ δ₀ δ y b r _ g hGen
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, r.gen.symm⟩)
  refine ⟨DiscriminantComplement.point2 hGen, fun U Φ s w m => ?_⟩
  obtain ⟨Δ, d0, t, e⟩ := DiscriminantComplement.exists_nonzero_polynomial_dvd b.basis hGen
  refine ((DiscriminantComplement.frequently_aeval_ne_zero d0 w).and_eventually (Filter.eventually_mem_set.2 (s.1.mem_nhds m))).mono fun w' q z => q.1 ?_
  have e' := (comp_aeval_apply τ (Φ w') Δ).symm.trans (congrArg (Φ w') e)
  rwa [map_mul, z, zero_mul, _root_.funext (s.2.2 w' q.2)] at e'

end ProjectiveVarieties2
