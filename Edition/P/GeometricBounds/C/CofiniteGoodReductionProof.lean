/- Reading edition
Proves that pointed and ideal good reduction hold at cofinitely many places by supplying
graded families and divisor facts to the general criterion.
-/

import P.GeometricBounds.S.SmoothIntegralModelsAtPlaces
import P.GeometricBounds.C.CofiniteCharacterReduction
import P.GeometricBounds.C.CofiniteUnramifiedQuotients
import P.GeometricBounds.F.FinitePointedCurveQuotients
import P.GeometricBounds.S.SmoothnessOfNormalFiltrationProof
import P.GeometricBounds.F.FiltrationTheoremAssembly

namespace ArithmeticCore.MilnorWood2
open StepBounds.CofiniteReduction Genus2.LaurentFiltrations

theorem good_reduction_cofinite : GoodReductionCofinite :=
  good_reduction_cofinite_of_parts (good_generators_step gradedFamily (PlaneCurveHeights.smoothness_of_normal_filtration gradedFamily)) characters_reduce_cofinite
    unramified_quotient_cofinite (StepBounds.Divisor2.finite_quotient_from_cells gradedFamily)

end ArithmeticCore.MilnorWood2
