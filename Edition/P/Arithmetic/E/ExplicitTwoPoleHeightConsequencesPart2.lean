/- Reading edition
Extracts equivariant lifting and height bounds for integral and suitable Néron models from
the combined two pole estimate at Ackermann level 28.
-/

import P.Arithmetic.V.VectorFiltrationThetaHeightBoundsPart2
import P.Arithmetic.T.TwoPoleHeightEstimateAssemblyPart2
import P.Arithmetic.N.NeronAuxiliaryParameterEstimates
import P.AbelianHeights.R.RelativeHeightBoundsAndExistencePart2
import P.AbelianHeights.F.FinitePlaceNormsAndHeightIndependencePart2
import P.AbelianHeights.F.FaltingsHeightBoundStatement
import P.AbelianHeights.T.TrivialNeronModelExample
import P.AbelianHeights.A.AbelianVarietyBaseChange
import P.AbelianHeights.F.FaltingsHeightVersusFormIdeal

namespace ArithmeticCore.Effective.TwoPoleHeights
open ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.Neron2

theorem equivariant_lift_exists : MultipliersEqSmoothOfNeronOrProper := (two_pole_height_bounds_ack vector_filtration_parameter_estimates neron_auxiliary_parameter_estimates auxiliaryFiltrationLevel_bound auxiliary_filtration_level_le_ack).1

theorem integral_model_height_bound_ack : conductorHeightBound fun g n d => ack 28 (g + n + d + 5) :=
  (two_pole_height_bounds_ack vector_filtration_parameter_estimates neron_auxiliary_parameter_estimates auxiliaryFiltrationLevel_bound auxiliary_filtration_level_le_ack).2.1

theorem neron_model_height_bound_ack : modelHeightBound fun g n d => ack 28 (g + n + d + 5) :=
  (two_pole_height_bounds_ack vector_filtration_parameter_estimates neron_auxiliary_parameter_estimates auxiliaryFiltrationLevel_bound auxiliary_filtration_level_le_ack).2.2

theorem abelian_model_height_bound_ack : faltingsHeightBound fun g n d => ack 28 (g + n + d + 5) := fun n K _ A hA S hS m hm =>
  faltings_comparison chart_baseChange_stable log_lattice_lower_bound_descent le_finLogNorm_of_local_bounds _ _ _ m _
    (fun x hx => integral_mem_range_algebraMap K A x hx.isIntegral) hm (integral_model_height_bound_ack n K A hA S hS m hm)

theorem models_exist_in_every_dimension : PointedCurveExistence := fun g => by
  obtain ⟨K, _, A, S, hg, hA, hS⟩ := exists_abelian_variety_of_dim g
  obtain ⟨m, hm, -⟩ := exists_regular_model_finite_height K A hA S hS
  exact ⟨K, ‹_›, A, S, m, hg, hA, hS, hm, fun L _ _ a => abelian_baseChange_exists K L a A⟩

end ArithmeticCore.Effective.TwoPoleHeights
