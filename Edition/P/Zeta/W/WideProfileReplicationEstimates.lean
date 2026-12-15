/- Reading edition
Computes cardinalities of replicated wide profile families and combines successive
replication costs into a single bound for the band approximation argument.
-/

module

public import P.Zeta.S.SegmentReindexing
public import P.Zeta.F.FlattenedIndexExpansion
public import P.Zeta.F.FinalDefectExponentBound
public import P.Zeta.N.NestedErrorChainBounds
public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.B.BinaryLayerDominanceTransfer
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.P.ProductExpansionEnergyDrop
public import P.Zeta.P.ProductExpansionRepetition
public import P.Zeta.S.SegmentOutputIndexing
public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem card_dyadic_wide_reindex {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ : ℕ) :
    (Fintype.card ((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) =
      2 ^ h₀ * Fintype.card (GridParameters Φ β r × Fin N₂) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  simp only [GridParameters, Fintype.card_prod, Fintype.card_fin, IndexSize.segmentCount]
  push_cast
  ring

theorem card_replicated_wide_reindex {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ N₃ N₄ : ℕ) :
    (Fintype.card ((Fin (IndexSize.segmentCount β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)) : ℝ) =
      N₄ * Fintype.card (((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem replicated_height_add_le {h N₃ N₄ factorN totalWeight4 E₁ K n L X : ℝ} (hh : 0 ≤ h) (hN₃ : 1 ≤ N₃) (hNFour : 1 ≤ N₄) (hOneLeFactor5 : 1 ≤ factorN)
    (hK : 0 ≤ K) (hE : 0 ≤ E₁) (hn : 2 ≤ n) (hX : X ≤ N₃ * (h * totalWeight4 * L + h * factorN * (E₁ + K * n ^ 2))) :
    N₄ * X + h ≤ h * (N₃ * N₄ * totalWeight4 * L) + h * (N₄ * (factorN * N₃)) * ((K + 1) * (E₁ + n ^ 2)) := by
  have h1 : N₄ * X ≤ N₄ * (N₃ * (h * totalWeight4 * L + h * factorN * (E₁ + K * n ^ 2))) :=
    mul_le_mul_of_nonneg_left hX (by linarith)
  have hQ : 1 ≤ N₄ * (factorN * N₃) := one_le_mul_of_one_le_of_one_le hNFour (one_le_mul_of_one_le_of_one_le hOneLeFactor5 hN₃)
  have hq : 1 ≤ N₄ * (factorN * N₃) * (K * E₁ + n ^ 2) :=
    one_le_mul_of_one_le_of_one_le hQ (by nlinarith [mul_nonneg hK hE])
  have h2 : h ≤ h * (N₄ * (factorN * N₃) * (K * E₁ + n ^ 2)) := le_mul_of_one_le_right hh hq
  have e : h * (N₃ * N₄ * totalWeight4 * L) + h * (N₄ * (factorN * N₃)) * ((K + 1) * (E₁ + n ^ 2)) =
      N₄ * (N₃ * (h * totalWeight4 * L + h * factorN * (E₁ + K * n ^ 2))) + h * (N₄ * (factorN * N₃) * (K * E₁ + n ^ 2)) := by ring
  rw [e]
  linarith

set_option maxHeartbeats 800000 in
theorem wide_profile_replication_estimate (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ,
    ∀ {B x bound12 Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {k₀ : ℤ} {h₀ N₂ N₃ N₄ eA baseOffset2 G' : ℕ} {E₁ D R o ε : ℝ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (Fintype.card (GridParameters Φ β r × Fin N₂)) → ParameterSet h η β r k₀ →
    r ≤ sc.n → 1 ≤ N₂ → (2 : ℝ) ^ h₀ ≤ Θ → (r * eA : ℝ) ≤ 2 ^ h₀ →
    100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    Θ ^ 300 ≤ N₃ → (N₃ : ℝ) ≤ Θ ^ 301 → Θ ^ 700 ≤ N₄ → (N₄ : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    baseOffset2 + (G' + 1) * r + 3 * sc.n ≤ eA → 3 * sc.n * Real.log sc.Y + sc.n ≤ eA * Real.log 2 →
    (eA : ℝ) * Real.log 2 ≤ bound12 → 5 * sc.n ≤ baseOffset2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) → 0 ≤ E₁ →
    D ≤ h * (∑ p : GridParameters Φ β r × Fin N₂, WeightSystem.wt (shiftedUnitFamily (β := β) h η p.1) η r 0 (MatrixExpBound.topScaleIndex η)) * (eA * Real.log 2) +
      h * Fintype.card (GridParameters Φ β r × Fin N₂) * E₁ →
    0 ≤ ε → 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) ≤ 1 / 2 →
    (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) * sc.n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    HasLocalProductExpansion w sc h η (fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1) (fun _ => 2 ^ eA) D R o ε →
    Nonempty (MatrixExpBound.StageExpansion w sc h η r (Λ := Fin (IndexSize.segmentCount β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄))
      (fun α => IndexSize.segmentOutput η β r h₀ α.1) (fun s => baseOffset2 + (G' + 1) * s) (C * (E₁ + sc.n ^ 2)) sc.n
      (Θ ^ 100 * Real.sqrt (N₃ * N₄) * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) + 3 * η)) := by
  obtain ⟨ceLeft, cDefect, hS⟩ := transfer_dominance_to_binary_layers hH
  obtain ⟨ceRight, hThreshold, rightExponent, hEval, hR⟩ := product_expansion_energy_drop hH
  obtain ⟨ceCenter, cExtended, CC, -, hC⟩ := product_expansion_repeat hH
  obtain ⟨ceFinal, hF⟩ := admissibleDefect_scale_consequences 1
  refine ⟨ceLeft + ceRight + ceCenter + ceFinal, cDefect + hThreshold + cExtended + 1, 4 + 2 * rightExponent, by linarith, fun ce hce => ?_⟩
  obtain ⟨cS, hS'⟩ := hS ce (by omega)
  obtain ⟨rightOffset, hR'⟩ := hR ce (by omega)
  obtain ⟨auxiliaryOffset, hC'⟩ := hC ce (by omega)
  obtain ⟨cF, hF'⟩ := hF ce (by omega)
  refine ⟨cS * 3 + rightOffset * 12 + auxiliaryOffset * 350 + cF + 602000 + ⌈rightExponent⌉₊, ?_⟩
  intro B x bound12 Θ w sc h η β r Φ _ _ _ k₀ h₀ N₂ N₃ N₄ eA baseOffset2 G' E₁ D R o ε hx hst hN hrn hN₂ hNThree hExponentBound8 hFinalCondition
    hN₃ hNThreeUpper hNFour hScaleAux13 hLogTLe2 he hYNormBound hELogTwo he₀ hSizePos2 hEvalRZero hD0 hDLe19 hONonneg ho hFirstNondeg2 hOpenAux2 hε0 hs hsn s0
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeH2 : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hst.scale9.hPowLeH
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hEtaPos : 0 < η := hst.etaPos
  have hEtaUpper : η ≤ 1 / 10000 := hst.step.scaleEta_pos_le_one
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.step.hNBound5
  have hThetaPowLeT : Θ ^ 602000 ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hst.step.pow_le
  have hcard : (Fintype.card (GridParameters Φ β r × Fin N₂) : ℝ) ≤ Θ := hst.step.names
  have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  obtain ⟨-, -, hScaleLower, hScaleUpper, hLoLeY, -⟩ := hF' hx (hst.mono hx (by omega) (by omega) le_rfl)
  have hOneLeLogY : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hOneLeLogHT : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hNLeTheta : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left hOneLeLogY (Nat.cast_nonneg (α := ℝ) sc.n)
    linarith [hst.hSymm, hst.hScaleBoundLeTheta]
  have hExponentSumLeN : ((cS * 3 + rightOffset * 12 + auxiliaryOffset * 350 + cF + 602000 + ⌈rightExponent⌉₊ : ℕ) : ℝ) ≤ sc.n := by
    have := hst.hLogHTLeN
    have h0 : (0 : ℝ) ≤ ((cS * 3 + rightOffset * 12 + auxiliaryOffset * 350 + cF + 602000 + ⌈rightExponent⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    exact (le_mul_of_one_le_right h0 hOneLeLogHT).trans this
  have hThresholdLeTheta : rightExponent ≤ Θ := by
    have h1 : rightExponent ≤ (⌈rightExponent⌉₊ : ℝ) := Nat.le_ceil rightExponent
    have h2 : (⌈rightExponent⌉₊ : ℝ) ≤ ((cS * 3 + rightOffset * 12 + auxiliaryOffset * 350 + cF + 602000 + ⌈rightExponent⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈rightExponent⌉₊ ≤ cS * 3 + rightOffset * 12 + auxiliaryOffset * 350 + cF + 602000 + ⌈rightExponent⌉₊)
    linarith
  have : NeZero N₂ := ⟨by omega⟩
  have : NeZero (IndexSize.segmentCount β r h₀) := ⟨by unfold IndexSize.segmentCount; positivity⟩
  have hOneLeNThree : (1 : ℝ) ≤ N₃ := le_trans (one_le_pow₀ hOneLeTheta) hN₃
  have hOneLeNFour : (1 : ℝ) ≤ N₄ := le_trans (one_le_pow₀ hOneLeTheta) hNFour
  have : NeZero N₃ := ⟨by intro h0; rw [h0] at hOneLeNThree; norm_num at hOneLeNThree⟩
  obtain ⟨hScaleEstimate, hoScaled, hNThreeEstimate, hNFourEstimate⟩ := SegmentReindex.nested_error_le_theta_pow_100 hT hΘ hThetaPowLeT hONonneg ho hOneLeNThree hNThreeUpper hOneLeNFour
  have hDefectAdmissible : admissibleDefect ce cS cDefect B x bound12 (Θ ^ 3) sc h η (2 ^ (h₀ + 1) * Fintype.card (GridParameters Φ β r × Fin N₂)) := by
    refine admissibleDefect.pow hx (by norm_num) ?_ (hst.mono hx (by omega) (by omega) le_rfl)
    push_cast
    have h2 : (2 : ℝ) ^ (h₀ + 1) ≤ 2 * Θ := by rw [pow_succ]; linarith
    calc (2 : ℝ) ^ (h₀ + 1) * (Fintype.card (GridParameters Φ β r × Fin N₂) : ℝ) ≤ (2 * Θ) * Θ :=
          mul_le_mul h2 hcard (Nat.cast_nonneg _) (by linarith)
      _ ≤ Θ * Θ * Θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)
      _ = Θ ^ 3 := by ring
  have hEpsilonLeHalf : ε ≤ 1 / 2 := by
    have hs1 : (2 : ℝ) ^ h₀ * ε ≤ 1 / 2 := by
      have := Real.sqrt_nonneg ((sc.n : ℝ) / 2 ^ h₀)
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ h₀) hEtaPos.le
      have := mul_add ((2 : ℝ) ^ h₀) ε η
      linarith
    exact (le_mul_of_one_le_left hε0 hOneLeTwoPow).trans hs1
  have hU := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) (1 / 1000 : ℝ)
  have h7 : 7 * sc.n ≤ eA := by omega
  obtain ⟨e', hEPrimeSpec, hEPrimeBound, s1, -⟩ := hS' (P := fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1) (m := r)
    (U := sc.T ^ (1 / 1000 : ℝ) / 2) hx hDefectAdmissible (fun α => wide_unit_profile_withinBounds hN α.1) hrn (by linarith) le_rfl hSizePos2
    (hEvalRZero.trans (le_self_pow₀ hOneLeTheta (by norm_num))) hD0
    (hDLe19.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hOneLeTheta (by norm_num)) (by linarith))) hONonneg
    (ho.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))) hε0 (by linarith) hELogTwo h7 hFinalCondition s0
  obtain ⟨s1'⟩ := SegmentReindex.expansion_of_reindexed hN s1
  have hePrimeLeEA : (e' : ℝ) ≤ eA := by exact_mod_cast hEPrimeSpec
  have heALeAdd : (eA : ℝ) ≤ e' + sc.n := by exact_mod_cast hEPrimeBound
  have hLogTwoLtOne : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSegmentCard := card_dyadic_wide_reindex (Φ := Φ) β r h₀ N₂
  have hIndexCardLeThetaSq : (Fintype.card ((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) ≤ Θ ^ 2 := by
    rw [hSegmentCard, sq]; exact mul_le_mul hNThree hcard (Nat.cast_nonneg _) (by linarith)
  have centralizerStarRing : admissibleDefect ce rightOffset hThreshold B x bound12 (Θ ^ 12) sc h η
      (Fintype.card ((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1))) :=
    admissibleDefect.pow hx (by norm_num) (hIndexCardLeThetaSq.trans (pow_le_pow_right₀ hOneLeTheta (by norm_num)))
      (hst.mono hx (by omega) (by omega) le_rfl)
  have hScaledDAddHLe : 2 ^ h₀ * (D + h) ≤ h * Θ ^ 12 := by
    calc (2 : ℝ) ^ h₀ * (D + h) ≤ Θ * (2 * h * Θ) :=
          mul_le_mul hNThree (by have := mul_le_mul_of_nonneg_left hOneLeTheta (by linarith : (0 : ℝ) ≤ h); linarith)
            (by linarith) (by linarith)
      _ = h * (2 * Θ ^ 2) := by ring
      _ ≤ h * Θ ^ 12 := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = Θ ^ 3 := by ring
          _ ≤ Θ ^ 12 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
  have hScaledONonneg : 0 ≤ Θ ^ 3 * o + sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) hONonneg) (Real.rpow_nonneg (by linarith) _)
  have hScaledErrorNonneg : 0 ≤ 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) :=
    add_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _)
  have hIndexBound : ∀ α : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      5 * sc.n ≤ baseOffset2 + (G' + 1) * (α.2 : ℕ) := fun α => he₀.trans (Nat.le_add_right _ _)
  have hfe : ∀ α : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      baseOffset2 + (G' + 1) * (α.2 : ℕ) + 2 * sc.n ≤ e' := by
    intro α
    have := Nat.mul_le_mul_left (G' + 1) (Nat.lt_succ_iff.1 α.2.2)
    omega
  have hNMulLogTwoLe := mul_le_mul_of_nonneg_left hLogTwoLtOne.le (Nat.cast_nonneg (α := ℝ) sc.n)
  have hMulLogTwoLe := mul_le_mul_of_nonneg_right heALeAdd hLogTwoPos.le
  obtain ⟨s2⟩ := hR' (P := MatrixExpBound.shiftedWeightSystem r fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1)
    (m := r) (f := fun α => baseOffset2 + (G' + 1) * (α.2 : ℕ)) N₃ hx centralizerStarRing (by positivity) (le_of_eq (by ring))
    (mul_nonneg (by positivity) (by linarith)) hScaledDAddHLe hScaledONonneg hScaleEstimate hrn
    ((mul_le_mul_of_nonneg_right hePrimeLeEA hLogTwoPos.le).trans hELogTwo) (by linarith) hScaledErrorNonneg hs
    (fun α => (SegmentReindex.shiftedWeight_bounds hN α).1) hIndexBound hfe
    (by calc (Θ ^ 12) ^ 25 = Θ ^ 300 := by ring
          _ ≤ _ := hN₃) hoScaled s1'
  have hwt := fun α : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) => SegmentReindex.shiftedWeight_bounds (h₀ := h₀) (N₂ := N₂) hN α
  set totalWeight : ℝ := ∑ α : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), WeightSystem.wt (MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1) α) η r 0 (MatrixExpBound.topScaleIndex η) with hWr
  set totalWeight4 : ℝ := ∑ α : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), WeightSystem.wt (MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1) α) η r 0 (MatrixExpBound.topScaleIndex η) * ((baseOffset2 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)
    with hWeightLe11
  have hsum : ∑ α : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), WeightSystem.wt (MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1) α) η r 0 (MatrixExpBound.topScaleIndex η) *
      ((e' : ℝ) - ((baseOffset2 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)) = e' * totalWeight - totalWeight4 := by
    rw [hWr, hWeightLe11, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have hOneLeParamCard : (1 : ℝ) ≤ Fintype.card (GridParameters Φ β r × Fin N₂) := by exact_mod_cast Fintype.card_pos
  have hWeightSumNonneg2 : 0 ≤ totalWeight := Finset.sum_nonneg fun α _ => (hwt α).2.1
  have hWeightSumLe2 : totalWeight ≤ r * (2 ^ h₀ * Fintype.card (GridParameters Φ β r × Fin N₂)) := by
    rw [← hSegmentCard, hWr]
    calc _ ≤ ∑ _α : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), (r : ℝ) := Finset.sum_le_sum fun α _ => (hwt α).2.2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hWeightedSumLe3 : totalWeight4 ≤ e' * totalWeight := by
    rw [hWeightLe11, hWr, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [mul_comm (e' : ℝ)]
    have hle : baseOffset2 + (G' + 1) * (α.2 : ℕ) ≤ e' := by have := hfe α; omega
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (hwt α).2.1
  have hW := SegmentReindex.two_pow_mul_sum_wt_eq (Φ := Φ) (h₀ := h₀) (N₂ := N₂) hN
  obtain ⟨hWeightEstimate, hWeightEstimate2⟩ := SegmentReindex.final_defect_le_theta_pow_350 (h := h) (n := sc.n) (r := r) (eA := eA) (e' := e') (H := 2 ^ h₀)
    (M₀ := Fintype.card (GridParameters Φ β r × Fin N₂)) (N₃ := N₃) (totalWeight := totalWeight) (totalWeight4 := totalWeight4) (E₁ := E₁) (D := D)
    (ε₁ := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) (C₂ := rightExponent) (Θ := Θ)
    hOneLeH2 hn2 (Nat.cast_nonneg _) (by exact_mod_cast hrn) hFirstNondeg2 hOneLeNThree hOneLeParamCard hOneLeTwoPow (by linarith) (by linarith) hePrimeLeEA
    (Nat.cast_nonneg _) hScaledErrorNonneg hsn hOpenAux2 hW hExponentBound8 hWeightSumNonneg2 hWeightSumLe2 hWeightedSumLe3 hΘ hDLe19 hNThree hcard hNThreeUpper hNLeTheta hThresholdLeTheta
  rw [← hSegmentCard, ← hsum] at hWeightEstimate2 hWeightEstimate
  obtain ⟨s2', -⟩ := HasLocalProductExpansion.mono (le_max_left _ (0 : ℝ)) le_rfl le_rfl le_rfl s2
  have hProductCardLeThetaPow : (Fintype.card (((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) ≤ Θ ^ 350 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc _ ≤ Θ ^ 2 * Θ ^ 301 := mul_le_mul hIndexCardLeThetaSq hNThreeUpper (Nat.cast_nonneg _) (by positivity)
      _ = Θ ^ 303 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
  have hExtendedDefect : admissibleDefect ce auxiliaryOffset cExtended B x bound12 (Θ ^ 350) sc h η (Fintype.card (((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) :=
    admissibleDefect.pow hx (by norm_num) hProductCardLeThetaPow (hst.mono hx (by omega) (by omega) le_rfl)
  have hsq : Real.sqrt N₃ ≤ Θ ^ 151 := by
    rw [show Θ ^ 151 = Real.sqrt ((Θ ^ 151) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt (hNThreeUpper.trans ?_)
    rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeTheta (by norm_num)
  have hThetaPowMulSqrtLe : (Θ ^ 12) ^ 13 * Real.sqrt N₃ ≤ Θ ^ 350 := by
    calc _ ≤ (Θ ^ 12) ^ 13 * Θ ^ 151 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Θ ^ 307 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
  have hfA : ∀ p : ((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃, ((baseOffset2 + (G' + 1) * (p.1.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ bound12 := fun p => by
    have hle : baseOffset2 + (G' + 1) * (p.1.2 : ℕ) ≤ eA := by have := hfe p.1; omega
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hLogTwoPos.le).trans hELogTwo
  have hWeightExpressionNonneg : 0 ≤ N₃ * (h * totalWeight4 * Real.log 2 + h * (Fintype.card ((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) *
      (E₁ + (3 + 2 * rightExponent) * sc.n ^ 2)) := by
    have hWeightedSumNonneg2 : 0 ≤ totalWeight4 := Finset.sum_nonneg fun α _ => mul_nonneg (hwt α).2.1 (Nat.cast_nonneg _)
    have hK0 : 0 ≤ (3 + 2 * rightExponent) * (sc.n : ℝ) ^ 2 := mul_nonneg (by linarith) (by positivity)
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hWeightedSumNonneg2) hLogTwoPos.le)
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)))
  obtain ⟨centerSolution⟩ := hC' (P := fun p : ((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1) p.1) (m := r)
    (f := fun p : ((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => baseOffset2 + (G' + 1) * (p.1.2 : ℕ)) N₄ hx hExtendedDefect (by positivity) hThetaPowMulSqrtLe
    (le_max_right _ _) (max_le hWeightEstimate2 (by positivity))
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hScaledONonneg) (Real.rpow_nonneg (by linarith) _)) hNThreeEstimate hrn hfA
    (by linarith) (by linarith) (fun p => (hwt p.1).1) (fun p => hIndexBound p.1)
    (by calc (Θ ^ 350) ^ 2 = Θ ^ 700 := by ring
          _ ≤ _ := hNFour) hScaleAux13 hLogTLe2 s2'
  obtain ⟨shiftedSolution⟩ := SegmentReindex.expansion_of_flattened_index (fun s => baseOffset2 + (G' + 1) * s) centerSolution
  refine ⟨(HasLocalProductExpansion.mono ?_ ?_ ?_ ?_ shiftedSolution).choose⟩
  · have hS : ∑ α : (Fin (IndexSize.segmentCount β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1), WeightSystem.wt (MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => IndexSize.segmentOutput η β r h₀ t.1) α) η r 0 (MatrixExpBound.topScaleIndex η) *
        ((baseOffset2 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 = N₃ * N₄ * totalWeight4 * Real.log 2 := by
      rw [← Finset.sum_mul, hWeightLe11]
      congr 1
      exact SegmentReindex.sum_wt_flatten_eq_mul (fun s => baseOffset2 + (G' + 1) * s)
    have hOneLeFactor5 : (1 : ℝ) ≤ Fintype.card ((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) := by
      rw [hSegmentCard]; exact one_le_mul_of_one_le_of_one_le hOneLeTwoPow hOneLeParamCard
    have hc3 : (Fintype.card (((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) = Fintype.card ((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) * N₃ := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    simp only [MatrixExpBound.stageDegreeBound2]
    rw [hS, card_replicated_wide_reindex β r h₀ N₂ N₃ N₄, hc3]
    refine (replicated_height_add_le (h := h) (totalWeight4 := totalWeight4) (K := 3 + 2 * rightExponent) (L := Real.log 2) (by linarith) hOneLeNThree hOneLeNFour hOneLeFactor5 (by linarith) hFirstNondeg2 hn2
      ?_).trans (le_of_eq ?_)
    · exact max_le hWeightEstimate hWeightExpressionNonneg
    · ring
  · rw [card_replicated_wide_reindex β r h₀ N₂ N₃ N₄]
  · exact hNFourEstimate
  · exact le_of_eq (by ring)

end ZetaTheory.SieveParams.Sieve
