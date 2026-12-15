/- Reading edition
Proves the valuation chart cover reduction by choosing a theta coordinate of maximal
valuation and using it to cover the specialization by charts.
-/

module
public import P.AbelianHeights.T.ThetaChartsAndFiniteLogNormBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem valuation_chart_cover : valuationChartCoverReduction := by
  intro hNonzero g M hM τ hτ L _ i F _ _ ρ hρ O
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ
    (fun c => O.valuation (thetaRatio2 hM ρ c)) ⟨zeroCharacteristic hM, Finset.mem_univ _⟩
  refine ⟨b, fun c => ?_⟩
  have h0 : thetaRatio2 hM ρ b ≠ 0 := hNonzero g M hM τ hτ L i F ρ hρ b
  have hpos : 0 < O.valuation (thetaRatio2 hM ρ b) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h0)
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
  exact hb c (Finset.mem_univ c)

end ArithmeticCore.AbelianHeights2
