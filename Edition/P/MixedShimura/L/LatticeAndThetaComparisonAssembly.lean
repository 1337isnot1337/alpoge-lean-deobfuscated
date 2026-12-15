/- Reading edition
Combines the Mumford–Tate algebra statement with weakly special lattice input to bound
independent lattice vectors, derives bounded theta comparison data, and records the
dependency structure among the main input statements.
-/

import P.MixedShimura.A.AlgebraicIndependenceAndSectionSpan
import P.MixedShimura.F.FinalStatementFromInputs
import P.MixedShimura.G.GermConstructionAuxiliaries
import P.MixedShimura.P.ProportionalVectorsAndFieldPreservation

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem independent_lattice_bound_of_inputs (h5 : MumfordTateAlgebraStatement) (hDegBound19 : WeaklySpecialLatticeStatement) : OrbitDimensionAndIntersectionFormula := combine_lie_domain_and_growth_bounds h5 hDegBound19
theorem bounded_theta_comparison_of_inputs (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) (a : hasModularRealizations) (p : UltralimitSpecializationStatement) (s : AnalyticFamilyThroughPointsStatement) : boundedThetaComparisonData :=
  orbit_slice_statement_of_inputs G l k b a.hMainResult p (optimal_subvariety_auxiliary_result G l k b s)
theorem input_dependency_summary : (MumfordTateAlgebraStatement → WeaklySpecialLatticeStatement → OrbitDimensionAndIntersectionFormula) ∧ (coefficientNorm2 → LieBlockAlgebraStatement → MixedCoordinateStatement → MumfordTateAlgebraStatement → FaithfulEmbeddingsFromColumns → SL → BoundedProjectorRealization) ∧
    ∀ (_ : GeometricAndArithmeticHypotheses) (_ : auxiliaryForms) (_ : Inputs2) (_ : factorization3), UltralimitSpecializationStatement ∧ boundedSectionSpan ∧ optFiniteOfCoreAndLift ∧ (hasModularRealizations → AnalyticFamilyThroughPointsStatement → boundedThetaComparisonData ∧ (AdaptedValuationEstimates → InducedHomFamilyExists)) :=
  ⟨combine_lie_domain_and_growth_bounds, final_statement_of_inputs, fun G l k b => ⟨ultralimit_specialization_holds G k b, bounded_section_span_of_inputs G l k b, theta_finiteness_holds G l b (ultralimit_specialization_holds G k b) (bounded_section_span_of_inputs G l k b),
    fun a s => ⟨bounded_theta_comparison_of_inputs G l k b a (ultralimit_specialization_holds G k b) s, uniform_family_holds G l k b (ultralimit_specialization_holds G k b) (bounded_theta_comparison_of_inputs G l k b a (ultralimit_specialization_holds G k b) s)⟩⟩⟩
end MixedShimura2
