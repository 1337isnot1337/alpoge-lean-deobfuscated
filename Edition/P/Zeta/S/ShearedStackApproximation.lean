/- Reading edition
Uses band approximant existence and stage hypotheses to bound the approximation error
between a transformed shear of stacked families and a target stack.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.S.StageProfileValuationDomination
public import P.Zeta.S.StageProfileNormEstimate
public import P.Zeta.S.ScaleArithmeticBounds
public import P.Zeta.A.ApproximationFromDomination
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.T.TransferredIndicatorWeightBounds
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

set_option maxHeartbeats 800000 in
theorem controlled_approx_sheared_stack (hS : ZeroEstimates.BandApproximantExists) : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    ScaleBounds7 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → AdmissibleWeight a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.scaledModuli a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.scaledModuli a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.scaledModuli a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ Fintype.card σ →
    ∀ (ζ : ∀ α, CellStableFamily w sc (q α) (boundedStepFamily h η (scaledIndicatorWeights A f) α))
      (ζ' : ∀ α, CellStableFamily w sc (e.scaledModuli a q α) (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α)),
    (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) → (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ' α)) →
      ControlledApprox (e.transformedShearFamily hH.inj wi t R'' hH.admissibleScale_weightTarget (StructuralData.stack fun α => (ζ α).toStructuralData)) (StructuralData.stack fun α => (ζ' α).toStructuralData)
        (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) + o₁ sc) := by
  obtain ⟨c₁, hA⟩ := StageProfileEstimates.stage_stack_dominates_valuation hS
  obtain ⟨c₂, hN⟩ := StageProfileEstimates.stage_transformed_stack_norm_le hS
  refine ⟨c₁ + 8 * c₂ + 1000, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl Rest _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE hInvTLe hMLeTheta
    hSup hSupBound6 hR1 hSqrtLe12 hfl hParameterAux2 hlo hLogQGap hWidthBounds hOrderAux2 hThetaEq2 hUT hM1 ζ ζ' hζ hζ'
  have hT := hE.prime_power_scale_of_bounds
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have down : ∀ c' : ℕ, c' ≤ c₁ + 8 * c₂ + 1000 →
      ScaleBounds7 c' Θ sc h η (Fintype.card σ) ∧ sc.T ^ c' ≤ (t : ℝ) ∧
      (∀ α, zc + c' * Real.log sc.T ≤ Real.log (q α) ∧ zc + c' * Real.log sc.T ≤ Real.log (e.scaledModuli a q α) ∧
        Real.log (q α) ≤ z ∧ Real.log (e.scaledModuli a q α) ≤ z) ∧
      (∀ α, ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) ∧
        ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (e.scaledModuli a q α)) ∧
      (∀ α, 20 * Θ + c' * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) := by
    intro c' hc'
    have hCoeffMulLogTLe : (c' : ℝ) * Real.log sc.T ≤ ((c₁ + 8 * c₂ + 1000 : ℕ) : ℝ) * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hLogTNonneg
    refine ⟨ScaleBounds7.mono hc' hE, (pow_le_pow_right₀ hOneLeT hc').trans hInvTLe, fun α => ?_, fun α => ?_, fun α => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hfl α
      exact ⟨by linarith, by linarith, h3, h4⟩
    · obtain ⟨h1, h2⟩ := hWidthBounds α
      exact ⟨by linarith, by linarith⟩
    · linarith [hThetaEq2 α]
  obtain ⟨hEBound, hInvTLe3, hDownOneAux, hDownOneBound, hDownOneFinal⟩ := down c₁ (by omega)
  have hAEstimate := hA hH hEBound hInvTLe3 hMLeTheta hSup hSupBound6 hR1 hSqrtLe12 hDownOneAux hParameterAux2 hlo hLogQGap hDownOneBound hOrderAux2 hDownOneFinal hUT ζ hζ
  obtain ⟨hTwoLeE, hHundredLeTSq, hDownTwoAux, hDownTwoBound, hDownTwoFinal⟩ := down c₂ (by omega)
  have hNEstimate := hN hH hTwoLeE hHundredLeTSq hMLeTheta hSup hSupBound6 hR1 hSqrtLe12 hDownTwoAux hParameterAux2 hlo hLogQGap hDownTwoBound hOrderAux2 hDownTwoFinal hUT hM1 ζ hζ
  have hTwoLeLogT : (2 : ℝ) ≤ Real.log sc.T := by
    have he1 := Real.exp_one_lt_d9
    have hExpTwoEq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hExpTwoLeT : Real.exp 2 ≤ sc.T := by
      have : Real.exp 2 ≤ 9 := by rw [hExpTwoEq]; nlinarith [Real.exp_pos 1]
      exact this.trans (le_trans (by norm_num : (9 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)).trans hT.1))
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) hExpTwoLeT
  have hTwoLeTheta : (2 : ℝ) ≤ Θ := hTwoLeLogT.trans hE.log_square_le_of_size
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowBound := hE.powerBound2
  have hOneLeHn : (1 : ℝ) ≤ Hn := by
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by have := hH.kLowerBound; omega⟩
    exact le_trans (by exact_mod_cast h1) h2
  have hLogHnNonneg : 0 ≤ Real.log Hn := Real.log_nonneg hOneLeHn
  have hEtaPos : 0 < η := hE.etaPos
  have hEtaLeOne : η ≤ 1 := hE.etaLe.trans (Real.rpow_le_one_of_one_le_of_nonpos hOneLeTheta (neg_nonpos.2 (Nat.cast_nonneg _)))
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hVarpiNonneg2 : 0 ≤ ϖ := hH.hVarpiNonneg
  have hCardSigmaNonneg : (0 : ℝ) ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have hCoordLeTwiceQ : ∀ α, (e.scaledModuli a q α : ℝ) ≤ 2 * q α := fun α => by
    exact_mod_cast ScaleArithmeticBounds.scaled_modulus_le_two_mul e hH.aPrime_le_add q α
  have hQRealPos : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hOneLeCoord : ∀ α, (1 : ℝ) ≤ e.scaledModuli a q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (e.scaledModuli a q α))
  obtain ⟨Q, hQDef⟩ : ∃ Q : σ → ℕ, Q = fun α => ⌈max (Real.exp lo) ((e.scaledModuli a q α : ℝ) * sc.T ^ 10)⌉₊ := ⟨_, rfl⟩
  have hOneLeMax : ∀ α, 1 ≤ max (Real.exp lo) ((e.scaledModuli a q α : ℝ) * sc.T ^ 10) := fun α =>
    le_max_of_le_right (one_le_mul_of_one_le_of_one_le (hOneLeCoord α) (one_le_pow₀ hOneLeT))
  have hMaxLeQ : ∀ α, max (Real.exp lo) ((e.scaledModuli a q α : ℝ) * sc.T ^ 10) ≤ Q α := fun α => by
    rw [hQDef]; exact Nat.le_ceil _
  have hQLtMaxAddOne : ∀ α, (Q α : ℝ) < max (Real.exp lo) ((e.scaledModuli a q α : ℝ) * sc.T ^ 10) + 1 := fun α => by
    rw [hQDef]; exact Nat.ceil_lt_add_one (by linarith [hOneLeMax α])
  have hQPos : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [hOneLeMax α, hMaxLeQ α]
  haveI : ∀ α, NeZero (Q α) := fun α => ⟨fun h0 => by have := hQPos α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have hQ : ∀ α, (e.scaledModuli a q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => (le_max_right _ _).trans (hMaxLeQ α)
  have hLoLeLogQ : ∀ α, lo ≤ Real.log (Q α) := fun α => by
    calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos lo) ((le_max_left _ _).trans (hMaxLeQ α))
  have hLogQUpper : ∀ α, Real.log (Q α) ≤ U - Real.log Hn - 20 * Real.log sc.T := fun α => by
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hLogFourLeTwo : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have hTwiceExpLoLeExp : 2 * Real.exp lo ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * Real.exp lo = Real.exp (Real.log 2 + lo) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have hTwiceCoordPowLeExp : 2 * ((e.scaledModuli a q α : ℝ) * sc.T ^ 10) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * ((e.scaledModuli a q α : ℝ) * sc.T ^ 10) ≤ 4 * (q α : ℝ) * sc.T ^ 10 := by
            nlinarith [hCoordLeTwiceQ α, pow_pos hTPos 10]
        _ = Real.exp (Real.log 4 + Real.log (q α) + Real.log (sc.T ^ 10)) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (hQRealPos α),
              Real.exp_log (pow_pos hTPos 10)]
        _ ≤ _ := by
            apply Real.exp_le_exp.2
            rw [Real.log_pow]
            push_cast
            linarith [hLogQGap α]
    have hTwiceMaxLeExp : 2 * max (Real.exp lo) ((e.scaledModuli a q α : ℝ) * sc.T ^ 10) ≤
        Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; exact max_le hTwiceExpLoLeExp hTwiceCoordPowLeExp
    have hQLeExp : (Q α : ℝ) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      linarith [hQLtMaxAddOne α, hOneLeMax α]
    calc Real.log (Q α) ≤ Real.log (Real.exp (U - Real.log Hn - 20 * Real.log sc.T)) :=
          Real.log_le_log (hQPos α) hQLeExp
      _ = _ := Real.log_exp _
  have hLogQLe : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    linarith [hLogQUpper α]
  have hQFamilySpec : ∀ α, w.VanishingWeights sc (Q α) (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α) := fun α =>
    Classical.choice ((hSup (transferredIndicatorWeights e h η lam A f α) (transferred_weights_within_bounds hH α)).1 (Q α) (hLoLeLogQ α)
      (by linarith [hLogQUpper α]))
  have hCoordValid : ∀ α, crossEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α)
      (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α) ≤ Θ := fun α => by
    have hOneLeY : 1 ≤ sc.Y := by linarith [sc.seven_le_Y]
    have hs : ∀ j μ, (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α) j μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun j μ hj =>
      ⟨((hQFamilySpec α).supp j μ hj).1, lt_of_lt_of_le ((hQFamilySpec α).supp j μ hj).2 sc.lo_le_Y⟩
    exact (crossEnergy_le_log_Y (hQFamilySpec α).toBoundedStep.1 (hQFamilySpec α).le_one hOneLeY hs).trans hE.secondUpperBound
  have hgp : ∀ α, crossEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α)
      (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α) ≤ Θ ^ 2 := fun α => (hCoordValid α).trans (by nlinarith)
  have hFamilySumBound : (∑ α, crossEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α)
      (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α)) ≤ Θ ^ 2 * (Fintype.card σ : ℝ) := by
    calc _ ≤ ∑ _α : σ, Θ ^ 2 := Finset.sum_le_sum fun α _ => hgp α
      _ = Θ ^ 2 * (Fintype.card σ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsG : Real.sqrt (∑ α, crossEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α)
      (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α)) ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    calc _ ≤ Real.sqrt (Θ ^ 2 * (Fintype.card σ : ℝ)) := Real.sqrt_le_sqrt hFamilySumBound
      _ = Θ * Real.sqrt (Fintype.card σ : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg Θ), Real.sqrt_sq (by linarith)]
  have hThetaLeTInvPow : ∀ n : ℕ, n ≠ 0 → n ≤ c₁ + 8 * c₂ + 1000 → Θ ≤ sc.T ^ ((n : ℝ)⁻¹) := fun n hn hnc =>
    ScaleArithmeticBounds.le_rpow_inv_of_pow_le4 hOneLeTheta hn hnc hThetaPowBound
  have hThetaLeTThousandth : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := hThetaLeTInvPow 1000 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have hThetaLeTEighth : Θ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have := hThetaLeTInvPow 8 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ Θ ^ c₂ := one_le_pow₀ hOneLeTheta
  have hThetaPowLeTEighth : Θ ^ c₂ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have hThetaPowEightLeT : (Θ ^ c₂) ^ 8 ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaPowBound
    have := ScaleArithmeticBounds.le_rpow_inv_of_pow_le4 (c := 8) (n := 8) hP1 (by norm_num) le_rfl hThetaPowEightLeT
    rw [one_div]; exact_mod_cast this
  have hSixLeTSixteenth : (6 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have hSixPowSixteenLeT : (6 : ℝ) ^ 16 ≤ sc.T :=
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (6 : ℝ) ≤ 10) 16).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 16 ≤ 5000))).trans hT.1
    have := ScaleArithmeticBounds.le_rpow_inv_of_pow_le4 (c := 16) (n := 16) (by norm_num : (1 : ℝ) ≤ 6) (by norm_num) le_rfl hSixPowSixteenLeT
    rw [one_div]; exact_mod_cast this
  have hSqrtCardLeTSixteenth : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have hCardLeTSixteenthSq : (Fintype.card σ : ℝ) ≤ (sc.T ^ (1 / 16 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
      exact hE.hMLePow.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
    calc Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt ((sc.T ^ (1 / 16 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hCardLeTSixteenthSq
      _ = sc.T ^ (1 / 16 : ℝ) := Real.sqrt_sq (by positivity)
  have hTPowProdEqQuarter : sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) * sc.T ^ (1 / 16 : ℝ) = sc.T ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hTPos, ← Real.rpow_add hTPos]; norm_num
  have hTQuarterMulEqHalf : sc.T ^ (1 / 4 : ℝ) * sc.T ^ (1 / 4 : ℝ) = sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hTPos]; norm_num
  have hTwoLeQuarterPow : (2 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : sc.T ^ (1 / 16 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    linarith
  have hOOnePos : 0 < o₁ sc := Real.rpow_pos_of_pos hTPos _
  have hOOneLeOne : o₁ sc ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hce : PrimePowerApproximation.thirdOrderTolerance sc ≤ o₁ sc := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hApproxTermNonneg : 0 ≤ PrimePowerApproximation.thirdOrderTolerance sc := (Real.rpow_pos_of_pos hTPos _).le
  have hCardDivTLeOOneSq : (Fintype.card σ : ℝ) / sc.T ≤ o₁ sc ^ 2 := by
    have h1 : (Fintype.card σ : ℝ) / sc.T ≤ sc.T ^ (1 / 1000 - 1 : ℝ) := by
      rw [Real.rpow_sub hTPos, Real.rpow_one]
      exact div_le_div_of_nonneg_right hE.hMLePow hTPos.le
    have h2 : o₁ sc ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 5) * 2) := by
      unfold o₁ PrimePowerApproximation.lowDigitSum; rw [Real.rpow_mul hTPos.le, Real.rpow_two]
    rw [h2]; exact h1.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  have hVarpiLeFour : ϖ ≤ 4 := by
    have hJPos : 0 < J := by linarith [hH.lowerBound7]
    have hl : Real.log J ≤ J := (Real.log_le_sub_one_of_pos hJPos).trans (by linarith)
    have hVarpiSqLeTen : ϖ ^ 2 ≤ 10 := by
      rw [hH.hWidthSq, div_le_iff₀ hJPos]; nlinarith
    nlinarith only [hVarpiSqLeTen, hH.hVarpiNonneg]
  set s := Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) with hs
  have hs0 : 0 ≤ s := add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hEtaPos.le _)) (Real.sqrt_nonneg _)
  have hSLeFour : s ≤ 4 := by
    have a1 : Real.sqrt ϖ ≤ 2 := (Real.sqrt_le_sqrt hVarpiLeFour).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num))
    have a2 : η ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hEtaPos.le hEtaLeOne (by norm_num)
    have a3 : Real.sqrt (o₁ sc) ≤ 1 := (Real.sqrt_le_sqrt hOOneLeOne).trans_eq Real.sqrt_one
    linarith
  have hVarpiLeSSq : ϖ ≤ s ^ 2 := by
    have : ϖ = Real.sqrt ϖ ^ 2 := (Real.sq_sqrt hH.hVarpiNonneg).symm
    have h0 : Real.sqrt ϖ ≤ s := by
      have := Real.rpow_nonneg hEtaPos.le (1 / 4 : ℝ); have := Real.sqrt_nonneg (o₁ sc); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg ϖ]
  have hSqrtEtaLeSSq : Real.sqrt η ≤ s ^ 2 := by
    have h4 : Real.sqrt η = (η ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hEtaPos.le, Real.sqrt_eq_rpow]; norm_num
    have h0 : η ^ (1 / 4 : ℝ) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.sqrt_nonneg (o₁ sc); linarith
    rw [h4]; nlinarith only [h0, Real.rpow_nonneg hEtaPos.le (1 / 4 : ℝ)]
  have hOOneLeSSq : o₁ sc ≤ s ^ 2 := by
    have : o₁ sc = Real.sqrt (o₁ sc) ^ 2 := (Real.sq_sqrt hOOnePos.le).symm
    have h0 : Real.sqrt (o₁ sc) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.rpow_nonneg hEtaPos.le (1 / 4 : ℝ); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg (o₁ sc)]
  set e₀ := Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) with heZeroEq
  have hErrorSumNonneg : 0 ≤ ϖ + Real.sqrt η + o₁ sc := add_nonneg (add_nonneg hVarpiNonneg2 (Real.sqrt_nonneg _)) hOOnePos.le
  have hEZeroNonneg : 0 ≤ e₀ := mul_nonneg (mul_nonneg (by linarith) hErrorSumNonneg) (Real.sqrt_nonneg _)
  have hEZeroUpper : e₀ ≤ 3 * Θ ^ c₂ * s ^ 2 * Real.sqrt (Fintype.card σ : ℝ) := by
    rw [heZeroEq]
    have : ϖ + Real.sqrt η + o₁ sc ≤ 3 * s ^ 2 := by linarith
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ Θ ^ c₂ * (3 * s ^ 2) * Real.sqrt (Fintype.card σ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hEZeroLeQuarterPow : e₀ ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : ϖ + Real.sqrt η + o₁ sc ≤ 6 := by
      have : Real.sqrt η ≤ 1 := (Real.sqrt_le_sqrt hEtaLeOne).trans_eq Real.sqrt_one
      linarith
    rw [heZeroEq, ← hTPowProdEqQuarter]
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ sc.T ^ (1 / 8 : ℝ) * 6 * sc.T ^ (1 / 16 : ℝ) :=
          mul_le_mul (mul_le_mul hThetaPowLeTEighth this hErrorSumNonneg (by positivity)) hSqrtCardLeTSixteenth (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by gcongr
  have hy : ∀ X : SampleDomain → ∀ α, ZMod (e.scaledModuli a q α), Uniform2 X →
      norm2 ((e.transformedShearFamily hH.inj wi t R'' hH.admissibleScale_weightTarget (StructuralData.stack fun α => (ζ α).toStructuralData)).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := hNEstimate X hX
    have h3 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
      rw [← hTPowProdEqQuarter]
      have hOneLeSixteenthPow : (1 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by linarith
      calc Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hOneLeSixteenthPow
    rw [← hTQuarterMulEqHalf]
    have h4 := mul_le_mul_of_nonneg_right hTwoLeQuarterPow (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ))
    linarith [hsG]
  have hPrimePowerApprox := PrimePowerApproximation.approx_of_dominates_and_norm (p := boundedStepFamily h η (transferredIndicatorWeights e h η lam A f)) hT hE.hMLePow (scaledRoot := Θ) hOneLeTheta hThetaLeTThousandth
    hgp (e.transformedShearFamily hH.inj wi t R'' hH.admissibleScale_weightTarget (StructuralData.stack fun α => (ζ α).toStructuralData)) hAEstimate hy hEZeroNonneg hEZeroLeQuarterPow hNEstimate hQ
    (fun α => ⟨hLoLeLogQ α, hLogQUpper α⟩) hLogQLe hQFamilySpec hζ'
  refine fun X hX => (hPrimePowerApprox X hX).trans ?_
  have hδ : Θ * Real.sqrt η + 3 * o₁ sc + PrimePowerApproximation.thirdOrderTolerance sc ≤ 5 * Θ * s ^ 2 := by
    have : Θ * Real.sqrt η ≤ Θ * s ^ 2 := mul_le_mul_of_nonneg_left hSqrtEtaLeSSq (by linarith)
    have : o₁ sc ≤ Θ * s ^ 2 := le_trans hOOneLeSSq (le_mul_of_one_le_left (sq_nonneg s) hOneLeTheta)
    linarith
  have hc : (Θ ^ c₂) ^ 2 * Θ ^ 10 ≤ Θ ^ (2 * (c₁ + 8 * c₂ + 1000)) := by
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ hOneLeTheta (by omega)
  exact ScaleArithmeticBounds.quadratic_error_bound hTwoLeTheta hP1 hs0 hSLeFour hCardSigmaNonneg hOOnePos.le hEZeroNonneg hEZeroUpper hsG hδ hCardDivTLeOOneSq hc

end ZetaTheory.WeightedStepFiberCompatibility
