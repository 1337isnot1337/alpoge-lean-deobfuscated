/- Reading edition
Proves that for any element in the fiber space of plain limit data, its normalized
truncation at radius R lies within distance two for all sufficiently large R.
-/

module
public import P.Zeta.S.ShearedBoxFamilies
public import P.PrimeCoordinates.R.RoundedFiltrationInterpolation
public import P.PrimeCoordinates.B.BoundedFiltrationsDiscretizationAndIntegrals
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.FiberNormUpperBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem eventually_dist_normalizeTrunc_le_two (w : ZeroEstimates.Setup2) (y : w.A.M.F) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → dist y (LocalModels.normalizeTrunc R y) ≤ 2 := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (PrimeCoordinates.tendsto_truncate y) 1 one_pos
  refine ⟨N, fun R hR => ?_⟩
  have h1 := hN R hR
  have h2 := EventMeasure.rounded_trunc_dist_le (mass_sub_eq_one w.A) R y
  rw [dist_comm] at h1
  linarith

end ZetaTheory.IsAdmissibleZeta.FiberNormUpperBound
