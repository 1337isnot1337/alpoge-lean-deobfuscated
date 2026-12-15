/- Reading edition
Derives that a degree-theory property holds for all sufficiently large constants, using an
eventual bound on section degree defects together with nonnegativity of the constant.
-/

module
public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
import P.Auxiliary.D.DiscriminantNodeErrorBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem eventually_nodeEvaluationBound : ∀ᶠ C in atTop, d.NodeEvaluationBound C := by
  obtain ⟨C₀, hSpec, h₀⟩ := (d.eventually_section_degree_defect_bound.and (eventually_ge_atTop (0 : ℝ))).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨ArithmeticModel.finite_basic_h_fiber_of_ne_zero E.toData2 E.fin (PrimeDefects2.cast_coprime_pair_ne_zero ℚ hp),
    PrimeDefects2.fiber_degree_and_reduction_error_bound d E h₀ hSpec hC hp⟩

end DegreeTheory
end AuxiliaryTheory
