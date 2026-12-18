/- Reading edition
Derives a further bound from the bounded polynomial hypothesis for integrality by applying
an auxiliary result to the identity embedding.
-/

import P.SpecialPoints.P.PeriodDomainHeightComparisonStatements
import P.SpecialPoints.E.ExponentialCoordinateExtension
import P.AdditionalResults.R.RealCoordinatesForComplexMatrices

set_option autoImplicit false
namespace PureShimuraBounds2.HeightSizeComparisons.NormalizedModelCoordinates

theorem frame_graph_parametrization (pow_bound_le_counting_bound : BoundedPolynomialForIntegrality) : FrameGraphParametrization := fun s ζ R a n q m f G G' T κ hR hm hN hA hM hS hκ hΓ => by
  have h := param_satisfies_tower_data (a := a) id Function.injective_id
  have r : 16 ≤ R := le_trans (by norm_num) hR
  have ha := hM.dim.1
  have hB : 16 * R ≤ A 3 R := by
    have h1 := hMulLeftLe ((PfaffianCounting.A.function_span_algebra.2.2 0 0 R 0).2.2 r)
    have h2 : A 1 R ≤ A 3 R := ack_mono_right 6 ((lt_ack_right 6 R).trans (lt_ack_right 6 _)).le
    refine le_trans ?_ (h1.trans h2)
    rw [pow_succ]
    exact Nat.mul_le_mul_right R (r.trans (Nat.le_self_pow (by norm_num) R))
  have cd : Fintype.card (Fin a ⊕ Fin a) = a + a := by simp
  obtain ⟨L, -, hRoutingLower, hRoutingCount, hAuxBound, hAuxSpec⟩ := exists_tower_extension_with_degree_bounds GrowthBounds.RegularZeroBounds.algebraic_extension_zero_bound GrowthBounds.RegularZeroBounds.galois_annihilator_height_bound GrowthBounds.RegularZeroBounds.complex_degree_closure_rules pow_bound_le_counting_bound
    (h.up (fun _ => id) (by omega) (GrowthBounds.GraphParametrization.hasBoundedPartials_mono h.bounded_partials (by omega)))
    (GrowthBounds.RegularZeroBounds.initial_chain_zero_bound _ _ (A 3 R) (by omega) (by rw [extended_family_length, cd]; omega)
      (((PfaffianCounting.A.function_span_algebra.1 _ _ _ 0).2.2.2.2.2.2.1 (extended_family_chain_contDiff id).1).2.1 _ (by omega))) le_rfl hR hm hN hA hM hS hκ hΓ
  obtain ⟨K, hK⟩ := GrowthBounds.RegularZeroBounds.scheme_class_from_zero_bound _ L 14 _ (by omega) (by norm_num) hRoutingLower (tower_zero_bound_mono hRoutingCount (by norm_num))
  exact ⟨_, inferInstance, inferInstance, L, K, complexChartCoords id, by omega, hK, h.hAnalytic2.continuous, param_injective, h.hFlatRep,
    fun i => i.rec hAuxBound fun p => hAuxSpec p.1 p.2⟩

end PureShimuraBounds2.HeightSizeComparisons.NormalizedModelCoordinates
