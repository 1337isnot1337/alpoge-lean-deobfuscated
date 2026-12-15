/- Reading edition
Proves that elements of pole orders k and k+1 in a genus gap algebra admit a polynomial
basis, a unique plane relation, finite fibers, and fibers matching roots of separable
specializations.
-/

import P.GeometricBounds.P.PolynomialBasesFromPoleResidues
import P.GeometricBounds.U.UniqueWeightedPlaneRelation
import P.GeometricBounds.G.GenericSeparabilityOfPlaneFibers
import P.GeometricBounds.P.PlaneEquationRootsAndAlgebraPoints

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem plane_equation_facts_holds : PlaneEquationFacts := by
  intro A γ k φ f hA hk hφ hf
  obtain ⟨n, b, -, hb⟩ := exists_distinct_pole_poly_basis hA hk hφ hf
  obtain ⟨c, hc⟩ := hb.exists_curve_equation hk hφ hf
  exact ⟨⟨b, hb⟩, ⟨c, hc, fun c' hc' => plane_relation_coeffs_unique hφ hf hc' hc⟩, hb.periodPoints_finite, fun d u hu =>
    ⟨eventually_separable_plane_fiber hk hφ hf hu, fun T => ⟨monic_F hk u T, natDegree_F hk u T, hb.bijOn_fiber_rootSet_of_separable hk hφ hf hu⟩⟩⟩

end ArithmeticCore.MilnorWood2.LaurentBasics
