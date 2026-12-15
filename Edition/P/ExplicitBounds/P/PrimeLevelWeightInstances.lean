/- Reading edition
Proves the per prime lattice weight estimate from an auxiliary root of 2⁻¹ inside the unit
interval, and supplies the Witt substitution property over fields of characteristic p.
-/

import P.ExplicitBounds.W.WeightedWittPerturbationAndAuxiliaryBounds
import P.ExplicitBounds.C.ChartWeightGeneratingSeriesBounds
import P.ExplicitBounds.W.WeightedWittSubstitutionInvariance

namespace ArithBounds.ProjectiveEstimates.OrderedLevels

theorem lattice_weight_estimate (p : ℕ) [Fact p.Prime] : chartWeightTailBounds p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hx⟩ := WeightedMonomials.exists_unit_interval_pow_eq_half
    (N := p ^ 2 ^ l) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨hAuxPoly, hAuxPolyBound⟩ := WeightedMonomials.chart_weight_series_ne_zero_ne_top2 p (s := s) (m := 2 ^ l) hx1
  exact ⟨x, hx0, hx1, hx, hAuxPoly, hAuxPolyBound, fun i y =>
    ⟨WeightedMonomials.chart_row_weight_series_bound p s l hx i y,
      WeightedMonomials.chart_weight_tail_bound p s l hl hx1 hx i y⟩⟩

theorem witt_substitution_holds (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    wittPowerSubstitutionProperties p K :=
  WeightedMonomials.witt_substitution_preservation p K

end ArithBounds.ProjectiveEstimates.OrderedLevels
