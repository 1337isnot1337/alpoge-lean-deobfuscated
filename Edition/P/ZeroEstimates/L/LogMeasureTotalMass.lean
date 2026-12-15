/- Reading edition
Computes the total mass of the measure with density 1/μ on [1,p) as log p and deduces
finiteness.
-/

module
public import P.PrimeCoordinates.L.LogCircleMeasureUniqueness

@[expose] public section

open MeasureTheory
noncomputable section
namespace ZeroEstimates.WeightSum
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {p : ℕ} [Fact p.Prime]

theorem logMeasure_univ3 : logMeasure p Set.univ = ENNReal.ofReal (Real.log p) := by
  have h := congrArg (fun m : Measure ℝ => m Set.univ) (AuxiliaryTheory.PrimeCoordinates.LogCircle.map_logMeasure_log (p := p))
  simp only [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero] at h
  exact h

theorem isFiniteMeasure_logMeasure : IsFiniteMeasure (logMeasure p) :=
  ⟨by rw [logMeasure_univ3]; exact ENNReal.ofReal_lt_top⟩

theorem logMeasure_real_univ : (logMeasure p).real Set.univ = Real.log p := by
  rw [Measure.real, logMeasure_univ3, ENNReal.toReal_ofReal
    (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

end ZeroEstimates.WeightSum
