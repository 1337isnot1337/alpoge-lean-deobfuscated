/- Reading edition
Proves that functions on an integrally closed curve correspond exactly to regular locally
bounded functions on the plane model, with characters parametrized by curve points.
-/

import P.GeometricBounds.F.FiniteCoverOfSeparablePlaneFibers
import P.GeometricBounds.R.RegularFunctionRepresentationByNormality

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem regular_functions_on_curve_holds : RegularFunctionStep := by
  intro hL hF B γ k d φ f u hB hk hφ hf he hN
  obtain ⟨b, x, H⟩ := exists_fiberBasisData hF hB hk hφ hf he
  obtain ⟨Δ, hΔ, hloc⟩ := exists_separable_fiber_detector H.cofinite
  obtain ⟨hS, hLoc⟩ := hloc.finite_cover_and_degree_eq hΔ hk H.natDegree
  refine ⟨Δ, x, hS, hLoc, H.point, fun y hy => H.projector_eq_zero_of_radius_lt hy, fun h => ⟨?_, H.exists_eq_eval_of_bounded hL.hData27 hS hloc hN⟩⟩
  rintro ⟨y, hy⟩
  obtain ⟨hPointSpec, hPointEq⟩ := H.eval_isLocallyBoundedRegular Δ y
  refine ⟨(hL.hData27 1 _ _ hS).2.2.1 _ _ hPointSpec fun z hz => (hy z hz).symm, fun β => ?_⟩
  obtain ⟨r, hr, M, hM⟩ := hPointEq β
  exact ⟨r, hr, M, fun z hz => (hy z ⟨mem_univ _, hz.2⟩).symm ▸ hM z hz⟩

end ArithmeticCore.MilnorWood2.LaurentBasics
