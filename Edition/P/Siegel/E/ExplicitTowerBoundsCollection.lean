/- Reading edition
Packages the explicit projection entry bound and bundles several explicit quantitative
estimates, including the pairing box bound and derived subalgebra index bound, into a
single conjunction.
-/

import P.Siegel.E.ExplicitProjectionEntryBounds
import P.Siegel.P.PairingBoxLowerBoundForReducedPoints
import P.Siegel.D.DerivedSubalgebraIndexBound
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RealSpanOfRationalSubspaces
import P.Siegel.T.TraceFormProjectionStructure

set_option autoImplicit false
namespace Siegel2

theorem explicit_projection_entry_bound : GrowthBounds.ExplicitProjectionEntryBound := explicit_projection_entry_bound_proof complex_structure_properties projection_structure_bounds
theorem explicit_bounds_bundle : ExplicitWeightedInverseBound ∧ ExplicitWeightedCoordinateBound ∧ ExplicitReducedMetricBounds ∧ ExplicitIntegerTraceBound ∧ ExplicitPairingBoxBound ∧ DerivedSubalgebraIndexBound ∧ GrowthBounds.ExplicitProjectionEntryBound :=
  ⟨explicit_inverse_weighted_estimate, explicit_weighted_coordinate_bound, explicit_reduced_metric_bounds, explicit_integer_entry_trace_bound, explicit_pairing_box_bound, derived_subalgebra_index_bound complex_structure_properties estimates3 projection_structure_bounds, explicit_projection_entry_bound⟩

end Siegel2
