/- Reading edition
Shows a degree-theory condition holds for all sufficiently large constants, obtained from
an eventual section degree defect bound by taking constants at least a fixed margin beyond
the threshold.
-/

module
public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
import P.Auxiliary.O.OffsetEvaluationSlopeEstimates
import P.Auxiliary.E.EvaluationDefectSumBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem eventually_valuationPairingLowerBound : ∀ᶠ C in atTop, d.ValuationPairingLowerBound C := by
  obtain ⟨C₀, hC₀⟩ := d.eventually_section_degree_defect_bound.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨EvaluationDefects.totalLocalDefect E, EvaluationDefects.total_local_defect_nonneg E, EvaluationDefects.sum_defect_log_le_global_bound d E hC₀ hC h₀,
    fun u ℓ _ _ hu hoff fin hz => EvaluationDefects.generic_fiber_pairing_lower_bound d E ℓ h₀ hu hoff fin hz⟩

end DegreeTheory
end AuxiliaryTheory
