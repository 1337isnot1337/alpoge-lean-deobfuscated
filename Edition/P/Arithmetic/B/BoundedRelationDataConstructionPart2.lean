/- Reading edition
Combines arithmetic input bounds, including radical comparison and bounded Bézout
relations, to construct integral relation data for elements with bounded values at all
infinite places.
Write X = a/c. The first three house bounds concern c, a and c − a, in that order.
-/

import P.Arithmetic.A.AuxiliaryRelationDataAndBoundsPart2

noncomputable section
namespace ArithmeticCore.F
open NumberField Module ArithmeticCore.HeightElimination

theorem relation_data_existence_of_inputs : RelationDataExistenceReduction := by
  intro hComparison hSplitData hSplit hApprox hBezoutAux F _ _ r hr X hXZero hX1 hw
  have hB : (0 : ℝ) ≤ 3 * (finrank ℚ F : ℝ) + 1 := by positivity
  obtain ⟨a, c, hc, hac, denominatorHouseBound, numeratorHouseBound, differenceHouseBound, hnc, hgcd⟩ := hComparison F X (3 * (finrank ℚ F : ℝ) + 1) hB hw
  have hcF : (c : F) ≠ 0 := fun h => hc (RingOfIntegers.coe_injective (by simpa using h))
  have haF : (a : F) ≠ 0 := by rw [hac]; exact mul_ne_zero hXZero hcF
  have ha : a ≠ 0 := fun h => haF (by simp [h])
  have hbF : ((c - a : 𝓞 F) : F) ≠ 0 := by
    have e : ((c - a : 𝓞 F) : F) = (1 - X) * (c : F) := by
      first
        | (push_cast; rw [hac]; ring)
        | (simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hac ⊢; rw [hac]; ring)
    rw [e]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hX1)) hcF
  have hb : c - a ≠ 0 := fun h => hbF (by simp [h])
  have hDivEqX : (a : F) / c = X := by rw [hac, mul_div_cancel_right₀ _ hcF]
  have hSplitDataX := hSplitData F a c ha hc hb
  rw [hDivEqX] at hSplitDataX
  obtain ⟨ua, na, a₂, hna, hADeg, hAFactorEq, hALog, hAMonic⟩ := hSplit F r hr a ha
  obtain ⟨ub, nb, b₂, hnb, hBDeg, hBFactorEq, hBLog, hBMonic⟩ := hSplit F r hr (c - a) hb
  obtain ⟨uc, hCNorm, c₂, hNC, hCDeg, hCFactorEq, hCLog, hCMonic⟩ := hSplit F r hr c hc
  obtain ⟨ζ, α, aScale, hsa, eα, na1, na2, hAlphaSpec4⟩ := hApprox F r (by omega) a ha
  obtain ⟨ξ, β, differenceScale, hBetaSpec, eβ, hBetaFirstBound, hBetaSecondBound, hBetaApprox⟩ := hApprox F r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, hBezoutEq, bezoutLogBound, bezoutHouseBound⟩ := hBezoutAux F a c hc
  refine ⟨⟨a, c, ua, ub, uc, na, nb, hCNorm, a₂, b₂, c₂, ζ, α, ξ, β, aScale, differenceScale, s₀, t₀, M₀,
    hAFactorEq, hBFactorEq, hCFactorEq, eα, eβ, hBezoutEq, hc, ⟨hna, hnb, hNC, hsa, hBetaSpec, hM⟩⟩, ?_⟩
  exact
    { hX := hac
      ha := ha
      hb := hb
      denominatorHouseBound := denominatorHouseBound
      numeratorHouseBound := numeratorHouseBound
      differenceHouseBound := differenceHouseBound
      hNormHeight2 := hnc
      gcd := hgcd
      radius2 := by linarith
      haStep := ⟨hADeg, hALog, hAMonic⟩
      hbStep := ⟨hBDeg, hBLog, hBMonic⟩
      sc := ⟨hCDeg, hCLog, hCMonic⟩
      aBalance := ⟨na1, na2, hAlphaSpec4⟩
      cBalance2 := ⟨hBetaFirstBound, hBetaSecondBound, hBetaApprox⟩
      bezoutLogBound := bezoutLogBound
      bezoutHouseBound := bezoutHouseBound }

end ArithmeticCore.F
