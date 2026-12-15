/- Reading edition
Proves that functions regular at the valuation center lie in the valuation ring, and that
units away from it are valuation units with a unit chart denominator.
-/

module
public import P.Arithmetic.V.ValuationCentersOnCharts

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.RegularGaussianRankBound
open StatementData MvPolynomial

theorem regular_mem_valuation_ring (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O)
    (hx : ∀ i, P.x i / P.x b ∈ O) (q : PrimeSpectrum (P.chart2 b))
    (hq : ∀ s : P.chart2 b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1) {y : P.K}
    (hy : P.RegularAt2 b q y) : y ∈ O := by
  obtain ⟨s, hs, hsy⟩ := hy
  have hs1 := hq s hs
  have hs0 : (s : P.K) ≠ 0 := by
    rintro h
    rw [h, map_zero] at hs1
    exact zero_ne_one hs1
  have hinv : (s : P.K)⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by rw [map_inv₀, hs1, inv_one])
  rw [← inv_mul_cancel_left₀ hs0 y]
  exact O.mul_mem _ _ hinv (mem_valuation_of_mem_chart P O b hQ hx hsy)

theorem unit_off_valuation_eq_one (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (q : PrimeSpectrum (P.chart2 b))
    (hq : ∀ s : P.chart2 b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1) {j : Fin P.r}
    (hj : P.g j = 1) {u : P.K}
    (hu : P.UnitOff2 b q u) :
    O.valuation u = 1 ∧ ∃ s ∈ P.chart2 b, O.valuation s = 1 ∧ s * u ∈ P.chart2 b := by
  obtain ⟨hu0, hreg⟩ := hu
  obtain ⟨N, h1, h2⟩ := hreg j
  simp only [hj, map_one, one_pow, one_mul] at h1 h2
  have hle := (O.valuation_le_one_iff u).2 (regular_mem_valuation_ring P O b hQ hx q hq h1)
  have hle' := (O.valuation_le_one_iff u⁻¹).2 (regular_mem_valuation_ring P O b hQ hx q hq h2)
  have hmul : O.valuation u * O.valuation u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  refine ⟨le_antisymm hle ?_, ?_⟩
  · calc (1 : _) = O.valuation u * O.valuation u⁻¹ := hmul.symm
      _ ≤ O.valuation u * 1 := by gcongr
      _ = O.valuation u := mul_one _
  · obtain ⟨s, hs, hSSpec⟩ := h1
    exact ⟨s, s.2, hq s hs, hSSpec⟩

end ArithmeticCore.EffectiveHeights.RegularGaussianRankBound
