/- Reading edition
Gives quantitative conditions under which band approximants yield a local product
expansion for wide profiles replicated by the ceiling of Θ⁴⁵⁰.
-/

module

public import P.Zeta.S.SplitActionControl
public import P.Zeta.T.TruncatedStageConstruction
public import P.Zeta.S.ShiftedStackNearZeta
public import P.Zeta.E.ExpansionRefinementStep
public import P.Zeta.W.WideProfileSupportAndWeightIdentities
public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.W.WeightProfileSupportBounds
public import P.Zeta.S.SelectedThresholdProfileConcentration
public import P.Zeta.C.CeilingPowerBounds
public import P.Zeta.D.DefectBudgetAssembly
public import P.Zeta.A.ArithmeticBudgetLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

set_option maxHeartbeats 800000 in
theorem exists_replicated_wide_expansion (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∀ β delta2 : ℝ, 0 < β → 0 < delta2 →
    ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧
    ∀ {B x bound12 Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ} {eq eq₁ : ℕ} {E D R o ν U δ δ₁ errorTerm5 : ℝ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (Fintype.card (GridParameters Φ β r)) → ParameterSet h η β r k₀ →
    (segmentDegree β r : ℝ) ≤ bound12 → 1 / β ≤ bound12 → Real.exp (-(k₀ * η)) ≤ bound12 →
    ∀ s : DefectVanishesOn.BlockApproximationData w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) stepFamily k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    ∀ ζ : ∀ α : Φ × Fin (r + 1), CellStableFamily w sc (2 ^ eq) ((stepFamily α).toBoundedStep h η), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
    ControlledApprox s.y (StructuralData.stack fun α => (ζ α).toStructuralData) (errorTerm5 * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
    sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 → 0 ≤ R → R ≤ Θ →
    0 ≤ o → o ≤ sc.T ^ (-(13 / 20 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ bound12 →
    0 ≤ δ → δ ≤ 1 / 100 → 0 ≤ δ₁ → δ₁ ≤ 1 / 100 → 0 ≤ errorTerm5 → errorTerm5 ≤ 1 →
    0 ≤ E → E ≤ (sc.n : ℝ) ^ 3 → 0 ≤ D → D ≤ h * Θ →
    D ≤ h * (∑ α, WeightSystem.wt (stepFamily α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      delta2 * h * Fintype.card (Φ × Fin (r + 1)) * (E + sc.n ^ 2) →
    0 ≤ ν → ν ≤ Real.sqrt (delta2 * r * Fintype.card (Φ × Fin (r + 1))) →
    eq₁ ≤ eq → (eq : ℝ) - eq₁ ≤ delta2 * sc.n →
    3 * sc.n * Real.log sc.Y + (delta2 + 20) * sc.n + 4 * segmentDegree β r ≤ eq * Real.log 2 →
    (errorTerm5 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Nonempty (HasLocalProductExpansion w sc h η (fun p : GridParameters Φ β r × Fin ⌈Θ ^ 450⌉₊ => shiftedUnitFamily (β := β) h η p.1)
      (fun _ => 2 ^ (eq₁ - 3 * segmentDegree β r - 9 * sc.n))
      (h * (∑ p : GridParameters Φ β r × Fin ⌈Θ ^ 450⌉₊, WeightSystem.wt (shiftedUnitFamily (β := β) h η p.1) η r 0 (MatrixExpBound.topScaleIndex η)) *
          ((eq₁ - 3 * segmentDegree β r - 9 * sc.n : ℕ) * Real.log 2) +
        C * h * Fintype.card (GridParameters Φ β r × Fin ⌈Θ ^ 450⌉₊) * (E + sc.n ^ 2))
      (Θ ^ 2100) (Θ ^ 300 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (Real.sqrt (C * sc.n * (δ + δ₁ + Real.sqrt η)))) := by
  obtain ⟨ceMin3, offsetOne, C₁, hC₁, hCut3⟩ := exists_split_action_controlled hH
  obtain ⟨ceSplit, offsetTwo, hsplit⟩ := exists_truncated_stage hH
  obtain ⟨ceDrop, offsetThree, C₃, hDropConstant, hDecrease⟩ := shifted_stack_near_zeta hH
  obtain ⟨ceAux, offsetFour, C₄, -, productConfig⟩ := exists_expansion_refined hH
  obtain ⟨ceSup, offsetFive, hsup⟩ := exists_good_modulus_general_window hH
  refine ⟨ceMin3 + ceSplit + ceDrop + ceAux + ceSup, offsetOne + offsetTwo + offsetThree + offsetFour + offsetFive, fun ce hce β delta2 hβ hDeltaPos => ?_⟩
  obtain ⟨c₁, hCut3⟩ := hCut3 ce (by omega)
  obtain ⟨c₂, hsplit⟩ := hsplit ce (by omega)
  obtain ⟨c₃, hDecrease⟩ := hDecrease ce (by omega)
  obtain ⟨c₄, productConfig⟩ := productConfig ce (by omega)
  obtain ⟨supConstant, hsup⟩ := hsup ce (by omega)
  have hA : 0 ≤ 60 / β + 1 := by positivity
  have hCombinedNonneg : 0 ≤ (6 * (60 / β + 1) + 11 + 2 * delta2) + C₁ * ((60 / β + 1) + 2) * (delta2 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) := by
    have : 0 ≤ C₁ * ((60 / β + 1) + 2) * (delta2 + 1) := by
      have : (0 : ℝ) ≤ C₁ := by linarith
      positivity
    have : 0 ≤ C₃ * (1 + (C₁ + 2)) := by nlinarith
    linarith
  refine ⟨((6 * (60 / β + 1) + 11 + 2 * delta2) + C₁ * ((60 / β + 1) + 2) * (delta2 + 1) + 2 +
      C₃ * (1 + (C₁ + 2))) + 600, c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + supConstant + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊,
    by linarith, ?_⟩
  intro B x bound12 Θ w sc h η r Φ _ _ _ stepFamily k₀ eq eq₁ E D R o ν U δ δ₁ errorTerm5 hx hS hN hRhoLeTheta hScaleAux hX s ζ hζ hApproxDist hStepLe hStepAux
    hSizePos2 hRLeTheta hONonneg ho hrn hEqLogLe hDeltaLower3 hδ hDeltaOneNonneg hδ₁ hε0 hkAux4 hENonneg hE hD0 hD6 hD hNuNonneg3 hν hEqOneLe hdiff hlo hNBound22
  set c := c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + supConstant + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊ with hcEq
  set combinedBound := (6 * (60 / β + 1) + 11 + 2 * delta2) + C₁ * ((60 / β + 1) + 2) * (delta2 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) with hCPos3
  set N := ⌈Θ ^ 450⌉₊ with hNEq3
  set θ := (segmentOffset β r).toNNReal with hThetaDef
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hScaleBoundLeTheta2 : bound12 ≤ Θ := hS.hScaleBoundLeTheta
  have hEtaPos : 0 < η := hS.etaPos
  have hEtaLe : η ≤ 1 / 10000 := hS.step.scaleEta_pos_le_one
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
  have hNNonneg : (0 : ℝ) ≤ sc.n := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hRCastLeN : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have ha0 : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hOneLeH : 1 ≤ h := (one_le_pow₀ hOneLeT).trans hS.scale9.hPowLeH
  have hHNonneg : 0 ≤ h := by linarith
  have hDeltaMulNNonneg : 0 ≤ delta2 * sc.n := mul_nonneg hDeltaPos.le hNNonneg
  have hOneLeLogHT : 1 ≤ Real.log (h * sc.T) := ArithmeticBudget.one_le_log_mul hOneLeH hT
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hCLeN : (c : ℝ) ≤ sc.n := by
    calc (c : ℝ) = c * 1 := (mul_one _).symm
      _ ≤ c * Real.log (h * sc.T) := mul_le_mul_of_nonneg_left hOneLeLogHT hc0
      _ ≤ sc.n := hS.hLogHTLeN
  have hCLower : (2000000 : ℝ) ≤ c := by exact_mod_cast (show 2000000 ≤ c by omega)
  have hConstantLeN : C₁ ≤ sc.n :=
    ((Nat.le_ceil C₁).trans (by exact_mod_cast (show ⌈C₁⌉₊ ≤ c by omega))).trans hCLeN
  have hCThreeLeN : C₃ ≤ sc.n :=
    ((Nat.le_ceil C₃).trans (by exact_mod_cast (show ⌈C₃⌉₊ ≤ c by omega))).trans hCLeN
  have hThetaPowLeT : Θ ^ c ≤ sc.T := hS.step.pow_le
  have hThetaPowNine : Θ ^ 9 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    CeilingPower.pow_le_rpow_of_pow_le2 hOneLeTheta hThetaPowLeT (by norm_num) (by push_cast; linarith)
  have hThetaPow460Le2 : Θ ^ 460 ≤ sc.T ^ (1 / 2000 : ℝ) :=
    CeilingPower.pow_le_rpow_of_pow_le2 hOneLeTheta hThetaPowLeT (by norm_num) (by push_cast; linarith)
  have hThetaPow228Le2 : Θ ^ 228 ≤ sc.T ^ (3 / 20 : ℝ) :=
    CeilingPower.pow_le_rpow_of_pow_le2 hOneLeTheta hThetaPowLeT (by norm_num) (by push_cast; linarith)
  obtain ⟨hContN, hNSqAux⟩ := CeilingPower.ceil_pow_and_sqrt_ceil_pow_le (Θ := Θ) (by linarith)
  have hThetaPowMono : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => pow_le_pow_right₀ hOneLeTheta hab
  have hTwiceThetaLeSq : 2 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hThetaNonneg
  have hTRootNonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos.le _
  have hParamCardLeTheta : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ Θ := hS.step.names
  have hNCastNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNPos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hSqrtEtaNonneg := Real.sqrt_nonneg η
  obtain ⟨hsq, hSqrtEtaBound⟩ := ArithmeticBudget.sqrt_eta_upper_and_lower_bounds hEtaPos hEtaLe
  have hDeltaAddSqrtNonneg : 0 ≤ δ + Real.sqrt η := by linarith
  have hDeltaSqrtNonneg : 0 ≤ 8 * δ₁ + Real.sqrt η := by linarith
  have hTwiceSumAddEtaNonneg : 0 ≤ 2 * (δ + Real.sqrt η) + η := by linarith
  have hDoubleDeltaErrorNonneg : 0 ≤ 2 * (8 * δ₁ + Real.sqrt η) + η := by linarith
  have hInvTNonneg : 0 ≤ (sc.T)⁻¹ := inv_nonneg.mpr hTPos.le
  have hTNegNineTenthsNonneg : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hTPos.le _
  have hTNegThirteenTwentieths : 0 ≤ sc.T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg hTPos.le _
  have hScaleCondition : admissibleDefect ce c₁ offsetOne B x bound12 Θ sc h η (Fintype.card (GridParameters Φ β r)) :=
    admissibleDefect.mono hx (by omega) (by omega) le_rfl hS
  have hDefectFive : admissibleDefect ce supConstant offsetFive B x bound12 Θ sc h η (Fintype.card (GridParameters Φ β r)) :=
    admissibleDefect.mono hx (by omega) (by omega) le_rfl hS
  have hTwiceCardLeThetaSix : ((2 * Fintype.card (GridParameters Φ β r) : ℕ) : ℝ) ≤ Θ ^ 6 := by
    push_cast; linarith [hThetaPowMono 2 6 (by norm_num)]
  have hTwiceCardLeThetaEighteen : ((2 * Fintype.card (GridParameters Φ β r) : ℕ) : ℝ) ≤ Θ ^ 18 := by
    push_cast; linarith [hThetaPowMono 2 18 (by norm_num)]
  have hProdCardLeThetaPow : ((Fintype.card (GridParameters Φ β r × Fin N) : ℕ) : ℝ) ≤ Θ ^ 700 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast
    calc (Fintype.card (GridParameters Φ β r) : ℝ) * N ≤ Θ * Θ ^ 451 := mul_le_mul hParamCardLeTheta hContN hNCastNonneg hThetaNonneg
      _ = Θ ^ 452 := by ring
      _ ≤ Θ ^ 700 := hThetaPowMono _ _ (by norm_num)
  have hDefectTwo : admissibleDefect ce c₂ offsetTwo B x bound12 (Θ ^ 6) sc h η (2 * Fintype.card (GridParameters Φ β r)) :=
    admissibleDefect.pow hx (by norm_num) hTwiceCardLeThetaSix (admissibleDefect.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have hDefectThree : admissibleDefect ce c₃ offsetThree B x bound12 (Θ ^ 18) sc h η (2 * Fintype.card (GridParameters Φ β r)) :=
    admissibleDefect.pow hx (by norm_num) hTwiceCardLeThetaEighteen (admissibleDefect.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have hDefectFour : admissibleDefect ce c₄ offsetFour B x bound12 (Θ ^ 700) sc h η (Fintype.card (GridParameters Φ β r × Fin N)) :=
    admissibleDefect.pow hx (by norm_num) hProdCardLeThetaPow (admissibleDefect.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  obtain ⟨hSubspaceBound, hEstimate2, hGramZero, hUNondeg, hDrop2, hDropAux, hUt⟩ := ArithmeticBudget.shifted_scale_bounds hΘ hThetaPowNine hStepLe hStepAux
  obtain ⟨-, hsupp⟩ := hsup (w := w) (m := r) hx hDefectFive hN.hKZeroNonpos hX hrn hUt
  have hX1 : 1 ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.hKZeroNonpos
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨this, hEtaPos.le⟩))
  have hLogEightMulExpNonneg : 0 ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_nonneg (by linarith)
  have hNLeTripleNLogY : (sc.n : ℝ) ≤ 3 * sc.n * Real.log sc.Y := by
    have : (0 : ℝ) ≤ r * Real.log (8 * Real.exp (-(k₀ * η))) := mul_nonneg hr0 hLogEightMulExpNonneg
    linarith
  have hEqOneCastLe : (eq₁ : ℝ) ≤ eq := by exact_mod_cast hEqOneLe
  have heqL : (eq : ℝ) * Real.log 2 ≤ eq := mul_le_of_le_one_right (Nat.cast_nonneg _) hLogTwoLeOne
  have hTwentyNLeScale : 20 * (sc.n : ℝ) ≤ bound12 := by linarith
  have hTwentyNLeEq : 20 * (sc.n : ℝ) ≤ eq := by linarith
  have hDeltaNLeScale : delta2 * sc.n ≤ bound12 := by linarith
  have hEqOneLower : 4 * segmentDegree β r + 20 * sc.n ≤ eq₁ := by
    have : ((4 * segmentDegree β r + 20 * sc.n : ℕ) : ℝ) ≤ eq₁ := by push_cast; linarith
    exact_mod_cast this
  have hCastEqOneSubEightN : ((eq₁ - 3 * segmentDegree β r - 8 * sc.n : ℕ) : ℝ) = eq₁ - 3 * segmentDegree β r - 8 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * segmentDegree β r - 8 * sc.n + 3 * segmentDegree β r + 8 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have hCastEqSubTwoN : ((eq - 3 * segmentDegree β r - 2 * sc.n : ℕ) : ℝ) = eq - 3 * segmentDegree β r - 2 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq - 3 * segmentDegree β r - 2 * sc.n + 3 * segmentDegree β r + 2 * sc.n = eq by omega)
    push_cast at this; linarith
  have hCastEqOneSubNineN : ((eq₁ - 3 * segmentDegree β r - 9 * sc.n : ℕ) : ℝ) = eq₁ - 3 * segmentDegree β r - 9 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * segmentDegree β r - 9 * sc.n + 3 * segmentDegree β r + 9 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have hLogYLeEqOneSubEightN : 3 * sc.n * Real.log sc.Y ≤ ((eq₁ - 3 * segmentDegree β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := by
    rw [hCastEqOneSubEightN]; exact ArithmeticBudget.lower_bound_le_adjusted_product hLogTwoPos hLogTwoLeOne hDeltaMulNNonneg hNNonneg ha0 hdiff hlo
  have hLogDecayBound : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * segmentDegree β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := hsupp.trans hLogYLeEqOneSubEightN
  have hmono : ∀ a b : ℕ, a ≤ b → (a : ℝ) * Real.log 2 ≤ b * Real.log 2 := fun a b hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hLogTwoPos.le
  have hLogDecayBound2 : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * segmentDegree β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 := hLogDecayBound.trans (hmono _ _ (by omega))
  have hLogYLeEqSubFourN : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * segmentDegree β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    hLogYLeEqOneSubEightN.trans (hmono _ _ (by omega))
  have hLogYLeEqSubTwoN : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * segmentDegree β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    hLogYLeEqSubFourN.trans (hmono _ _ (by omega))
  have hReducedEqLogLeScale : ((eq - 3 * segmentDegree β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ bound12 := (hmono _ _ (by omega)).trans hEqLogLe
  have hEqSubFourNLogLeScale : ((eq - 3 * segmentDegree β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ bound12 := (hmono _ _ (by omega)).trans hEqLogLe
  have hScaledErrorLe : C₁ * errorTerm5 ≤ 1 / 400 := ArithmeticBudget.mul_eps_le_inv_four_hundred hε0 hSqrtEtaNonneg hn1 hTwentyNLeEq hConstantLeN hNBound22
  have hErrorAddSqrtNonneg : 0 ≤ C₁ * errorTerm5 + Real.sqrt η := add_nonneg (mul_nonneg (by linarith) hε0) hSqrtEtaNonneg
  have hε₁ : C₁ * errorTerm5 + Real.sqrt η ≤ 1 := by linarith
  have hErrorAddEtaNonneg : 0 ≤ C₁ * errorTerm5 + Real.sqrt η + η := by linarith
  have hε₂ : C₁ * errorTerm5 + Real.sqrt η + η ≤ 1 / 2 := by linarith
  have hδ₂ : 2 * (δ + Real.sqrt η) + η ≤ 1 := by linarith
  have hDoubleDeltaErrorLeOne : 2 * (8 * δ₁ + Real.sqrt η) + η ≤ 1 := by linarith
  have ho' : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  obtain ⟨ho₁, ho₂, hOffsetBound, hOffsetAux⟩ := ArithmeticBudget.error_terms_le_rpow_neg_half hΘ hOneLeT hThetaPow228Le2 hONonneg ho (Real.sqrt_nonneg _) hNSqAux
  obtain ⟨hLambdaBound, hLambdaAux, hΛ, he₀⟩ := ArithmeticBudget.replicate2 hΘ hOneLeT hThetaPow460Le2 hNCastNonneg hContN (Real.sqrt_nonneg _) hNSqAux
  have hNuSqLe : ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * (delta2 * r) := by
    have h0 : 0 ≤ delta2 * r * Fintype.card (Φ × Fin (r + 1)) :=
      mul_nonneg (mul_nonneg hDeltaPos.le hr0) (Nat.cast_nonneg _)
    have := pow_le_pow_left₀ hNuNonneg3 hν 2
    rw [Real.sq_sqrt h0] at this
    linarith
  have hDeltaRLeTheta : delta2 * r ≤ Θ := by
    have := mul_le_mul_of_nonneg_left hRCastLeN hDeltaPos.le
    linarith
  obtain ⟨u, hUSpec⟩ := hCut3 (e' := eq - 3 * segmentDegree β r - 2 * sc.n) (e₂ := eq₁ - 3 * segmentDegree β r - 4 * sc.n) (deltaScaled := delta2 * r)
    hx hScaleCondition hN hRhoLeTheta hScaleAux hX s hSubspaceBound hEstimate2 hSizePos2 hRLeTheta hD0 hD6 hONonneg ho' hrn hEqLogLe hDeltaLower3 (by linarith) hDeltaOneNonneg (by linarith) hNuNonneg3
    hNuSqLe hDeltaRLeTheta (by omega) (by omega) (by omega) hLogDecayBound2
  have hApproxEstimate := hUSpec hLogYLeEqSubTwoN ζ hζ errorTerm5 hε0 hkAux4 hApproxDist
  have hCeilLe : MatrixExpBound.topScaleIndex η ≤ logTwoIndex η :=
    Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hEtaPos.le)
  have hWithinBoundsMono : ∀ P : WeightSystem, P.withinBounds r 0 (MatrixExpBound.topScaleIndex η) → P.withinBounds r k₀ (logTwoIndex η) := fun P hP =>
    ⟨hP.1, hP.2.1, hP.2.2.1, fun j k hjk =>
      ⟨le_trans hN.hKZeroNonpos (hP.2.2.2 j k hjk).1, lt_of_lt_of_le (hP.2.2.2 j k hjk).2 hCeilLe⟩⟩
  have hStepWithin : ∀ x : GridParameters Φ β r, (liftedStepFamily (β := β) h η stepFamily x).withinBounds r 0 (MatrixExpBound.topScaleIndex η) := wide_stepFamily_withinBounds hN (block_stepFamily_withinBounds hN s)
  have hUpperWithin : ∀ x : GridParameters Φ β r, (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x).withinBounds r 0 (MatrixExpBound.topScaleIndex η) :=
    wide_unit_profile_withinBounds hN
  have hFamilyWithinBounds : ∀ x : GridParameters Φ β r, (liftedStepFamily (β := β) h η stepFamily x).withinBounds r k₀ (logTwoIndex η) := fun x => hWithinBoundsMono _ (hStepWithin x)
  have hShiftWithin : ∀ x : GridParameters Φ β r, (excessWeightFamily (Φ := Φ) (β := β) (r := r) h η k₀ x).withinBounds r k₀ (logTwoIndex η) := fun x =>
    ZetaTheory.SieveParams.withinBounds_weightAt_excess hN x.1.2 (Nat.lt_succ_iff.mp x.2.isLt)
  have hUpperShiftWithin : ∀ x : GridParameters Φ β r, (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x).withinBounds r k₀ (logTwoIndex η) := fun x =>
    ZetaTheory.SieveParams.towerOutputBound.wide_unit_profile_grid_bounds hN.h_pos hN.etaPos hN.betaPos hN.beta_le_one_twentieth hN.one_le_r hN.hKZeroNonpos x
  have hThetaValueNonneg : 0 ≤ segmentOffset β r := by linarith [(oddTheta_bounds hN).1]
  have hThetaCoe : (θ : ℝ) = segmentOffset β r := by rw [hThetaDef]; exact Real.coe_toNNReal _ hThetaValueNonneg
  have hInvTLeTheta : (sc.T)⁻¹ ≤ (θ : ℝ) := by
    rw [hThetaCoe]
    have : (sc.T)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith [(oddTheta_bounds hN).1]
  have hThetaLeOne : (θ : ℝ) ≤ 1 := by rw [hThetaCoe]; exact (oddTheta_bounds hN).2
  have hS0 : 0 ≤ ∑ l, (levelFraction β r l : ℝ) := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hSumLeRhoSucc : ∑ l, (levelFraction β r l : ℝ) ≤ segmentDegree β r + 1 := sum_wide_coefficients_le hN
  have hCOneLeTheta : C₁ ≤ Θ := by linarith
  have hRhoEq : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by simp [shiftedLevelCount]
  obtain ⟨hSumEstimate, hDistMapLe⟩ := ArithmeticBudget.dist_map_le (S := ∑ l, (levelFraction β r l : ℝ)) (W := (Fintype.card (GridParameters Φ β r) : ℝ))
    (ρ := (shiftedLevelCount β r : ℝ)) (X := delta2 * r + 1) hΘ hS0 (by linarith) hD0 hD6 (by linarith) hCOneLeTheta hHNonneg
    (Nat.cast_nonneg _) hParamCardLeTheta (Nat.cast_nonneg _) (by linarith)
    (add_nonneg (mul_nonneg hDeltaPos.le hr0) zero_le_one) (by linarith)
  have hWeightedSumLe : (∑ l, (levelFraction β r l : ℝ)) * D + C₁ * h * Fintype.card (GridParameters Φ β r) * shiftedLevelCount β r * (delta2 * r + 1) ≤
      h * Θ ^ 6 := by linarith
  obtain ⟨splitData⟩ := hsplit (K := liftedStepFamily (β := β) h η stepFamily) (P' := excessWeightFamily (Φ := Φ) (β := β) (r := r) h η k₀)
    (P := shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η) (m := r) (e := eq - 3 * segmentDegree β r - 2 * sc.n)
    (ex := eq - 3 * segmentDegree β r - 4 * sc.n) (e₂ := eq₁ - 3 * segmentDegree β r - 4 * sc.n) (e₃ := eq₁ - 3 * segmentDegree β r - 8 * sc.n)
    (ε := C₁ * errorTerm5 + Real.sqrt η) (U := U - 3 * Θ) (R := Θ ^ 6) θ u.u hx hDefectTwo hN.hKZeroNonpos hX hrn hFamilyWithinBounds hShiftWithin hUpperShiftWithin hInvTLeTheta
    hThetaLeOne (wide_stepFamily_pointwise_bound hN s) (wide_upper_sub_theta_eq_unit_profile hN) hGramZero hUNondeg (by positivity) le_rfl hSumEstimate hWeightedSumLe
    (add_nonneg (mul_nonneg hThetaNonneg hONonneg) hTNegNineTenthsNonneg) ho₁ hReducedEqLogLeScale hDeltaAddSqrtNonneg (by linarith) hDeltaSqrtNonneg (by linarith) hErrorAddSqrtNonneg hε₁ hLogYLeEqSubTwoN
    (by omega) (by omega) (by omega) (by omega) hLogDecayBound hApproxEstimate u.rat u.abv u.upper u.mod
  have hThetaSixCubeLe : (Θ ^ 6) ^ 3 ≤ Θ ^ 18 := by rw [← pow_mul]
  have hWeightedSumAddHLe : (∑ l, (levelFraction β r l : ℝ)) * D + C₁ * h * Fintype.card (GridParameters Φ β r) * shiftedLevelCount β r * (delta2 * r + 1) + h ≤
      h * Θ ^ 18 := hDistMapLe.trans (mul_le_mul_of_nonneg_left (hThetaPowMono 6 18 (by norm_num)) hHNonneg)
  have hThetaPowerLeN : (Θ ^ 18) ^ 25 ≤ (N : ℝ) := by rw [← pow_mul]; exact Nat.le_ceil _
  have hThetaPowLower : (22 : ℝ) ≤ Θ ^ 18 := by linarith [le_self_pow₀ hOneLeTheta (show 18 ≠ 0 by norm_num)]
  have hInvTLeNegHalfPow : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  obtain ⟨v, hVProp3, hVAux12, hVBound2, hVEstimate⟩ := hDecrease N hx hDefectThree hDrop2 hDropAux (by positivity) hThetaSixCubeLe (by linarith) hWeightedSumAddHLe
    (add_nonneg (add_nonneg (mul_nonneg hThetaNonneg hONonneg) hTNegNineTenthsNonneg) hTNegNineTenthsNonneg) ho₂ hrn hReducedEqLogLeScale hTwiceSumAddEtaNonneg hδ₂ hDoubleDeltaErrorNonneg hDoubleDeltaErrorLeOne hErrorAddEtaNonneg hε₂ hStepWithin hUpperWithin (by norm_num) hThetaPowLower hInvTNonneg hInvTLeNegHalfPow
    (by omega) hLogYLeEqSubFourN hThetaPowerLeN hLambdaBound splitData
  set D₃ : ℝ := (N : ℝ) * ((∑ l, (levelFraction β r l : ℝ)) * D + C₁ * h * Fintype.card (GridParameters Φ β r) * shiftedLevelCount β r *
      (delta2 * r + 1) + h - h * (∑ α, WeightSystem.wt (cappedWeights θ (liftedStepFamily (β := β) h η stepFamily) α) η r 0 (MatrixExpBound.topScaleIndex η)) *
      ((eq - 3 * segmentDegree β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) +
      C₃ * h * Fintype.card (GridParameters Φ β r) * N * ((sc.n : ℝ) ^ 2 + (C₁ * errorTerm5 + Real.sqrt η + η) * sc.n *
        (((eq - 3 * segmentDegree β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2) with hRewriteLeft
  have hv' : HasUniformPathApproximation v ((Θ ^ 18) ^ 13 * Real.sqrt N) (max D₃ 0)
      (Real.sqrt N * (Θ * o + sc.T ^ (-(9 / 10 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ))) :=
    pathApprox_mono hVProp3 le_rfl (le_max_left _ _) le_rfl
  have hEtaLeInvTenPow : η ≤ 1 / 10 ^ 4 := le_of_le_of_eq hEtaLe (by norm_num)
  have hWNonneg2 : 0 ≤ ∑ x, WeightSystem.wt (cappedWeights θ (liftedStepFamily (β := β) h η stepFamily) x) η r 0 (MatrixExpBound.topScaleIndex η) :=
    Finset.sum_nonneg fun x _ => (top_window_weight_bounds hEtaPos hEtaLeInvTenPow ((cappedWeights_withinBounds θ hStepWithin x).2.1)).1
  have hWpNonneg : 0 ≤ ∑ x, WeightSystem.wt (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x) η r 0 (MatrixExpBound.topScaleIndex η) :=
    Finset.sum_nonneg fun x _ => (top_window_weight_bounds hEtaPos hEtaLeInvTenPow ((hUpperWithin x).2.1)).1
  have hEqSubTwoNLogNonneg : 0 ≤ ((eq - 3 * segmentDegree β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) hLogTwoPos.le
  have hMaxDThreeLe : max D₃ 0 ≤ h * Θ ^ 700 := by
    refine max_le ?_ (mul_nonneg hHNonneg (by positivity))
    exact ArithmeticBudget.weighted_defect_le_theta_pow_700 hΘ hNCastNonneg hContN hDistMapLe
      (mul_nonneg (mul_nonneg (mul_nonneg hHNonneg hWNonneg2) (Nat.cast_nonneg _)) hLogTwoPos.le) (by linarith) (by linarith) hHNonneg
      (Nat.cast_nonneg _) hParamCardLeTheta hNNonneg (by linarith) hErrorAddEtaNonneg (by linarith) hEqSubTwoNLogNonneg (by linarith)
  have hUpperProdWithin : ∀ p : GridParameters Φ β r × Fin N, (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η p.1).withinBounds r 0 (MatrixExpBound.topScaleIndex η) :=
    fun p => wide_unit_profile_withinBounds hN p.1
  haveI : Nonempty (Fin N) := ⟨⟨0, hNPos⟩⟩
  obtain ⟨st⟩ := productConfig (P := fun p : GridParameters Φ β r × Fin N => shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η p.1) (m := r)
    (e₃ := eq₁ - 3 * segmentDegree β r - 8 * sc.n) (e'' := eq₁ - 3 * segmentDegree β r - 9 * sc.n) v hx hDefectFour hDrop2 hDropAux (by positivity) hLambdaAux
    (le_max_right _ _) hMaxDThreeLe (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (add_nonneg (mul_nonneg hThetaNonneg hONonneg) hTNegNineTenthsNonneg) hTNegNineTenthsNonneg)) hTNegNineTenthsNonneg) hOffsetBound hrn hEqSubFourNLogLeScale hTwiceSumAddEtaNonneg hδ₂ hDoubleDeltaErrorNonneg hDoubleDeltaErrorLeOne hUpperProdWithin
    hv' hVBound2 hVEstimate (by positivity) hΛ (mul_nonneg (by positivity) hInvTNonneg) he₀ hVAux12 (by omega) (by omega) (by omega)
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have hParamCardEq : (Fintype.card (GridParameters Φ β r) : ℝ) = Fintype.card (Φ × Fin (r + 1)) * ((segmentDegree β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)), Fintype.card_fin]; push_cast; ring
  have hWeightSumLe4 : ∑ x, WeightSystem.wt (cappedWeights θ (liftedStepFamily (β := β) h η stepFamily) x) η r 0 (MatrixExpBound.topScaleIndex η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((segmentDegree β r : ℝ) + 1) * r := by
    rw [← hParamCardEq]
    calc _ ≤ ∑ _x : GridParameters Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (top_window_weight_bounds hEtaPos hEtaLeInvTenPow ((cappedWeights_withinBounds θ hStepWithin x).2.1)).2
      _ = _ := by simp
  have hUpperWeightSumLe : ∑ x, WeightSystem.wt (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x) η r 0 (MatrixExpBound.topScaleIndex η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((segmentDegree β r : ℝ) + 1) * r := by
    rw [← hParamCardEq]
    calc _ ≤ ∑ _x : GridParameters Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (top_window_weight_bounds hEtaPos hEtaLeInvTenPow ((hUpperWithin x).2.1)).2
      _ = _ := by simp
  have hSumMulWeightEq : (∑ l, (levelFraction β r l : ℝ)) * (∑ α, WeightSystem.wt (stepFamily α) η r 0 ⌈Real.log 1.9 / η⌉) =
      ∑ x : GridParameters Φ β r, WeightSystem.wt (liftedStepFamily (β := β) h η stepFamily x) η r 0 (MatrixExpBound.topScaleIndex η) := by
    rw [sum_wide_stepFamily_weight hN stepFamily]
    congr 1
    exact Finset.sum_congr rfl fun α _ => (stepFamily_weight_eq_extended_weight hN s α).symm
  have hRPrimeLe3 : (segmentDegree β r : ℝ) ≤ (60 / β + 1) * sc.n := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 60 * (r : ℝ) / β from div_nonneg (by positivity) hβ.le)
    have h2 : 60 * (r : ℝ) / β ≤ 60 / β * sc.n := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hβ.le
    have h3 : (segmentDegree β r : ℝ) = (⌈60 * (r : ℝ) / β⌉₊ : ℝ) := rfl
    rw [h3]; linarith
  have hErrorLogSqLe : (C₁ * errorTerm5 + Real.sqrt η + η) * sc.n * (((eq - 3 * segmentDegree β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
      (C₁ + 2) * (sc.n : ℝ) ^ 2 := by
    have hSqrtEtaMulLe : 1 * Real.sqrt η ≤ (C₁ + 1) * Real.sqrt η := mul_le_mul_of_nonneg_right (by linarith) hSqrtEtaNonneg
    have hErrorSumLe : C₁ * errorTerm5 + Real.sqrt η + η ≤ (C₁ + 2) * (errorTerm5 + Real.sqrt η) := by linarith
    have y2 : (((eq - 3 * segmentDegree β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤ (eq : ℝ) ^ 2 :=
      pow_le_pow_left₀ hEqSubTwoNLogNonneg ((hmono _ _ (by omega)).trans heqL) 2
    calc _ ≤ (C₁ + 2) * (errorTerm5 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hErrorSumLe hNNonneg) y2 (sq_nonneg _)
            (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hNNonneg)
      _ = (C₁ + 2) * ((errorTerm5 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2) := by ring
      _ ≤ (C₁ + 2) * (sc.n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hNBound22 (by linarith)
  have hCardEstimate := DefectBudget.combined_defect_budget_le (h := h) (N := (N : ℝ)) (M := (Fintype.card (Φ × Fin (r + 1)) : ℝ))
    (n := (sc.n : ℝ)) (r := (r : ℝ)) (r' := (segmentDegree β r : ℝ)) (ρ := (shiftedLevelCount β r : ℝ)) (delta2 := delta2) (C₁ := C₁) (C₃ := C₃)
    (E := E) (D := D) (ε := C₁ * errorTerm5 + Real.sqrt η + η) (L := Real.log 2) (A := 60 / β + 1) (K₁ := C₁ + 2)
    (eq := (eq : ℝ)) (eA := ((eq₁ - 3 * segmentDegree β r - 9 * sc.n : ℕ) : ℝ)) (e' := ((eq - 3 * segmentDegree β r - 2 * sc.n : ℕ) : ℝ))
    hHNonneg (by exact_mod_cast hNPos) hM1 hn1 hr0 hRCastLeN ha0 hA hRPrimeLe3 hRhoEq hDeltaPos.le (by linarith) (by linarith) hENonneg hLogTwoPos.le
    hLogTwoLeOne hD hS0 hSumLeRhoSucc hSumMulWeightEq (sum_capped_wide_weight hN s) hWNonneg2 hWeightSumLe4 hWpNonneg hUpperWeightSumLe (by rw [hCastEqSubTwoN]; linarith)
    (by rw [hCastEqSubTwoN]; linarith) (by rw [hCastEqOneSubNineN]; linarith) (by rw [hCastEqOneSubNineN]; linarith) (by linarith) hErrorLogSqLe
  have hDThreeAddLe : D₃ + h ≤ h * ((N : ℝ) * ∑ x, WeightSystem.wt (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x) η r 0 (MatrixExpBound.topScaleIndex η)) *
      (((eq₁ - 3 * segmentDegree β r - 9 * sc.n : ℕ) : ℝ) * Real.log 2) +
      combinedBound * h * (Fintype.card (Φ × Fin (r + 1)) * ((segmentDegree β r : ℝ) + 1) * N) * (E + (sc.n : ℝ) ^ 2) := by
    rw [hRewriteLeft, hParamCardEq]; exact hCardEstimate
  have hProdWeightSumEq : ∑ p : GridParameters Φ β r × Fin N, WeightSystem.wt (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η p.1) η r 0 (MatrixExpBound.topScaleIndex η) =
      (N : ℝ) * ∑ x, WeightSystem.wt (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x) η r 0 (MatrixExpBound.topScaleIndex η) := by
    rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]
  have hProdCardEq : ((Fintype.card (GridParameters Φ β r × Fin N) : ℕ) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((segmentDegree β r : ℝ) + 1) * N := by
    rw [Fintype.card_prod (GridParameters Φ β r), Fintype.card_fin]; push_cast; rw [hParamCardEq]
  refine (HasLocalProductExpansion.mono ?_ ?_ ?_ ?_ st).elim fun s' _ => ⟨s'⟩
  · rw [hProdWeightSumEq, hProdCardEq]
    refine ArithmeticBudget.max_defect_add_le hHNonneg ?_ ?_ hENonneg hn1 hCombinedNonneg hDThreeAddLe
    · exact mul_nonneg (mul_nonneg hHNonneg (mul_nonneg hNCastNonneg hWpNonneg)) (mul_nonneg (Nat.cast_nonneg _) hLogTwoPos.le)
    · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (by linarith))
        (by exact_mod_cast hNPos)
  · rw [← pow_mul]
  · exact hOffsetAux
  · exact ArithmeticBudget.dist_le2 hNNonneg hDeltaLower3 hDeltaOneNonneg hSqrtEtaNonneg hSqrtEtaBound (by linarith)

end ZetaTheory.SieveParams.Sieve
