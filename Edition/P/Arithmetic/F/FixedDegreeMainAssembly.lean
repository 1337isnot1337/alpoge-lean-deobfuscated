/- Reading edition
Integral scaling estimates imply adelic basis reduction. The proof combines lattice
finiteness, a basis adapted to successive minima and bounds for the sizes of its vectors.
-/

import P.Arithmetic.P.PairedTorsionStageConstruction
import P.Arithmetic.A.AdmissibleMinimaAndArchimedeanSize
import P.Arithmetic.L.LocalIndicesAndMinimaLogSum

namespace ArithmeticCore.FixedDegree2

theorem fixed_degree_main_theorem : BasisReductionFromIntegralScaling :=
  assemble_auxiliary_estimates local_lattice_denominator_bound bounded_admissible_finite_of_denom exists_minima_basis_of_finiteness
      archimedean_size_properties
    minima_basis_sizes_monotone minima_upper_bound_of_house_bound minima_log_sum_bound

end ArithmeticCore.FixedDegree2
