/- Reading edition
Transfers a base quantitative estimate to a number field L using band approximant
existence and a restricted action.
-/

module

public import P.Zeta.D.DepthProfileConstructionStatements
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.A.AsymptoticSliceAssemblyBounds

@[expose] public section

noncomputable section

namespace ZetaTheory

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_estimate_of_base (hq : profileFamilyStatement) (hh : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) : galoisProfileStatement L := by
  intro w₀ β₀ hβ₀ hBetaAux
  obtain ⟨ϖ, hgen, hconj, hVarpiSpec⟩ := GridApproximation.exists_restricted_action (L := L)
  obtain ⟨c₁, C, hc₁, hQ⟩ := hq β₀ hβ₀ hBetaAux
  obtain ⟨c₁', C', hConstantsSpec, hB⟩ := GridApproximation.exists_slice_assembly_bounds w₀ ϖ hβ₀ hBetaAux hc₁ C
  refine ⟨c₁', C', hConstantsSpec, fun ϑ δ hThetaSpec hδ A => ?_⟩
  set aNonnegPart : ℝ := max A 0 with hAMem
  have hANonnegPartNonneg : 0 ≤ aNonnegPart := le_max_right _ _
  obtain ⟨deltaRat, hScaleLe, hB1⟩ := hB ϑ hThetaSpec δ hδ
  obtain ⟨h₀', hBound, hQLower⟩ := hQ ϑ deltaRat hThetaSpec hScaleLe (3 * aNonnegPart + 12)
  refine ⟨max h₀' (2 * aNonnegPart + 8), lt_max_of_lt_left hBound, fun a => ?_⟩
  obtain ⟨aQ, hAQSpec, hQBound⟩ := hQLower a
  obtain ⟨baseBound3, hTwoLe⟩ := hB1 aNonnegPart a aQ hANonnegPartNonneg
  obtain ⟨c₀, hCZeroSpec, hc₀, hR1⟩ := GridApproximation.exists_uniform_cone_approximation w₀ hgen hconj hVarpiSpec hβ₀ hBetaAux aNonnegPart a aQ baseBound3 hANonnegPartNonneg
  obtain ⟨a', x₂, hApproxBound⟩ := hTwoLe c₀ hCZeroSpec
  obtain ⟨c, hCSpec, hSqBound⟩ := hR1 hAQSpec
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨xQ, hQEstimate⟩ := hQBound B
  obtain ⟨x₁, hSqEstimate⟩ := hSqBound B
  refine ⟨max (max xQ x₁) (max x₂ 1), fun x hx η hη hEtaLeMaxRpow n hn hn' => ?_⟩
  have hxQ : xQ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hEtaLeNegHRpow : η ≤ x ^ (-h₀') :=
    le_trans hEtaLeMaxRpow (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have hEtaLeNegTwoAAddEightRpow : η ≤ x ^ (-(2 * aNonnegPart + 8)) :=
    le_trans hEtaLeMaxRpow (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have hNLeRpow : (n : ℝ) ≤ x ^ (0.95 : ℝ) :=
    le_trans hn' (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hx1 hThetaSpec.le) hn
    exact_mod_cast h1
  obtain ⟨N, M, f, hN, hM, hsize, hJoin, hFamilySpec, hFamilyBound⟩ := hQEstimate x hxQ η hη hEtaLeNegHRpow n hn hNLeRpow
  obtain ⟨⟨hK1, hKBound, hKSpec, hAux4_2, hAux5_2, hKFinal⟩, hfin⟩ :=
    hApproxBound x hx₂ η hη hEtaLeNegTwoAAddEightRpow n hn1 hn hn' N M f hN hM hsize hJoin hFamilySpec
  refine ⟨GridApproximation.goodSliceCard N n M (GridApproximation.binaryPrecision aNonnegPart x), GridApproximation.badSliceCard N n M (GridApproximation.binaryPrecision aNonnegPart x),
    GridApproximation.goodShiftedProfiles (n := n) (M := M) f (GridApproximation.binaryPrecision aNonnegPart x),
    GridApproximation.badSliceProfiles (n := n) (M := M) f (GridApproximation.binaryPrecision aNonnegPart x) η x, hK1, hKBound, hKSpec, hAux4_2, hAux5_2, hKFinal, ?_⟩
  intro w hw sc h hInduct3 τ q _ hqLower hTwoLe2 J
  obtain ⟨G, m, ν, sc', hnz, hStageBound, hGPrime, hSFiftyLe, hOmega, hn'', hT', heBound, hτ', hDepth3, hFamily1, hFamily2_2, hQThreeLeQTwoAux, ⟨stageWitness⟩,
    hAnalytic23, hNuNonneg6, hNuEq, hnx, hLocal33⟩ :=
    hSqEstimate x hx₁ η hη hEtaLeNegTwoAAddEightRpow n hn1 hn' N M f hN hM hsize hJoin w hw sc h hInduct3 q hqLower hTwoLe2
  haveI := hnz
  have hOneLeH : 1 ≤ h := hStageBound.joinShiftedUnit.2.2.2.2.2.2.1
  obtain ⟨⟨hLeOne, hKeyBound, hDAux, he, hLeG, hBLeG⟩, hNormSq, hBNine, hPartition⟩ :=
    hfin h hOneLeH hSFiftyLe q (GridApproximation.fullModulus q (GridApproximation.binaryPrecision aNonnegPart x) (x ^ c₀) m) hqLower hTwoLe2 hFamily1 hQThreeLeQTwoAux ν hNuNonneg6 hNuEq τ
  have hP := hFamilyBound (GridApproximation.fullModulus q (GridApproximation.binaryPrecision aNonnegPart x) (x ^ c₀) m) hFamily1 hFamily2_2 w.toBase5 sc' h hDepth3
  have hNegRpowNonneg : (0 : ℝ) ≤ x ^ (-(3 * aNonnegPart + 12)) := Real.rpow_nonneg (by linarith) _
  have hW := GridApproximation.cmFieldPropertiesProof w sc h f q (GridApproximation.binaryPrecision aNonnegPart x) w₀ ϖ hStageBound τ hN hM hn1 hAnalytic23 hNegRpowNonneg hLeOne hKeyBound
    (hDAux.trans hGPrime) hNuNonneg6 he (hLeG.trans hGPrime) (hBLeG.trans hGPrime) hLocal33 sc' hOmega hn'' hT' heBound hτ' hP ⟨stageWitness⟩ x hnx J
  exact GridApproximation.conjugateBoxSumApprox.mono hW hNormSq hBNine
    (hPartition.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left A 0))))

end ZetaTheory
