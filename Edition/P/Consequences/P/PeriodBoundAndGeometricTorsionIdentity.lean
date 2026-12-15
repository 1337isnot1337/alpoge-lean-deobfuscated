/- Reading edition
Combines earlier results to bound nonzero complex lattice periods below and establish the
normalized product identity over all nonzero geometric p-torsion points.
-/

module
public import P.Consequences.T.TorsionProductsAndLargeImage
public import P.Consequences.C.ComplexWeierstrassPeriodExistence
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers
public import P.Consequences.S.ShortestPeriodLowerBound
public import P.Consequences.E.EvenEisensteinRecurrenceFromWeierstrassPPart2

@[expose] public section

namespace ArithmeticResults

theorem lattice_period_lower_bound : LatticePeriodLowerBound :=
  period_lower_bound even_eisenstein_recurrence

theorem geometric_torsion_product_identity : GeometricTorsionProductIdentity :=
  have hu := exists_complex_weierstrass_periods
  have hf := weierstrassP_surjective_and_fibers
  have hg := uniformization_of_wp_fibers hf
  have hn := discriminant_product_of_wp_fibers hf
  have hb := product_lower_bound_of_cyclic_identity hu
    (uniformization_to_cyclic_identity hg hn prime_cyclic_overlattice_exists) lattice_discriminant_norm_bound
    lattice_period_lower_bound
  have hc := torsion_product_bounds_combined hb
    (torsion_structure_of_uniformization hu hg hn lattice_discriminant_scaling)
  torsion_bound_via_complex_embedding point_op_comm_baseChange_map
    (torsion_points_from_closure isAlgebraic_of_finite_aut_stable) pTorsion_basis_of_card_sq hc

end ArithmeticResults
