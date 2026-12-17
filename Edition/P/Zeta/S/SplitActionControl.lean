/- Reading edition
Defines a minimum threshold for the exponent parameter from absolute constants and
proves, under the band approximant hypothesis, existence of constants and a split matrix
approximation whose controlled approximation error transfers from the step families to
the lifted families. The names `offset15`, `baseConst5`, `threshold3`, and `bound12`
carry meaningless numeric suffixes. The name `hRhoLeTheta` bounds the segment degree,
`hEvalRZero` states R ≤ Θ, and `hCardNamesLeTheta` bounds a grid cardinality.
-/

module
public import P.Zeta.S.SplitProfileApproximationData
public import P.Zeta.G.GoodModuliForGridIntervals
public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.W.WideScaleMainAssembly
public import P.Zeta.S.SteppedProfileWithinBounds
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.R.RegularFamilyUniqueness
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.P.ParameterRegimeScaleBounds
public import P.Zeta.R.RatioErrorBounds
public import P.Zeta.H.HeightErrorAggregate
public import P.Zeta.C.CoefficientErrorBounds
public import P.Zeta.W.WideErrorSqrtEtaBound
public import P.Zeta.S.ScaledErrorAndModulusBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

def ceMinBound (offset15 : ℕ) (baseConst5 C₁ C₂ C₃ C₄ : ℝ) : ℕ :=
  4 * (⌈|baseConst5| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1) ^ 2 + offset15 + 100

set_option maxHeartbeats 800000 in
theorem exists_split_action_controlled (hH : BandApproximantExists) : ∃ (threshold3 C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ,
    ∀ {B x bound12 Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ} {eq eq₁ e' e₂ : ℕ} {D R o ν deltaScaled U δ δ₁ : ℝ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (Fintype.card (GridParameters Φ β r)) → ParameterSet h η β r k₀ →
    (segmentDegree β r : ℝ) ≤ bound12 → 1 / β ≤ bound12 → Real.exp (-(k₀ * η)) ≤ bound12 →
    ∀ s : DefectVanishesOn.BlockApproximationData w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) stepFamily k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ bound12 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * deltaScaled → deltaScaled ≤ Θ →
    e' + 3 * segmentDegree β r + 2 * sc.n ≤ eq → e₂ + 2 * segmentDegree β r + 2 * sc.n ≤ eq₁ → e₂ + 2 * sc.n ≤ e' →
    r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₂ * Real.log 2 →
    ∃ u : SplitMatrixApproximation w sc h η β r Φ stepFamily k₀ e' e₂
        ((∑ l, (levelFraction β r l : ℝ)) * D + C * h * Fintype.card (GridParameters Φ β r) * shiftedLevelCount β r * (deltaScaled + 1))
        (Θ ^ 6) (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹
        (3 * sc.n * Real.log sc.Y) (U - 3 * Θ) (δ + Real.sqrt η) (8 * δ₁ + Real.sqrt η),
      3 * sc.n * Real.log sc.Y ≤ e' * Real.log 2 → ∀ ζ : ∀ α : Φ × Fin (r + 1), CellStableFamily w sc (2 ^ eq) ((stepFamily α).toBoundedStep h η),
        (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        ControlledApprox s.y (StructuralData.stack fun α => (ζ α).toStructuralData) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        ∀ J' : ∀ x : GridParameters Φ β r, w.VanishingWeights sc (2 ^ e') ((liftedStepFamily (β := β) h η stepFamily x).toBoundedStep h η),
          ControlledApprox u.u (StructuralData.stack fun x => (J' x).toRationalApproximantFamily.toStructuralData)
            ((C * ε + Real.sqrt η) * Real.sqrt (Fintype.card (GridParameters Φ β r))) := by
  classical
  obtain ⟨offset15, baseConst5, C₁, C₂, C₃, C₄, hM⟩ := wide_scale_main
  obtain ⟨scaleConst, scaleThreshold, hS⟩ := exists_good_modulus_general_window hH
  obtain ⟨finalConst, hF⟩ := admissibleDefect_scale_consequences (max (max offset15 scaleThreshold) 100)
  refine ⟨max finalConst scaleConst, max (max offset15 scaleThreshold) 100, 9 * |C₁| + |C₃| + 2,
    by have := abs_nonneg C₁; have := abs_nonneg C₃; linarith, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cS, hScaleSpec⟩ := hS ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max cF cS) (ceMinBound offset15 baseConst5 C₁ C₂ C₃ C₄), ?_⟩
  intro B x bound12 Θ w sc h η β r Φ _ _ _ stepFamily k₀ eq eq₁ e' e₂ D R o ν deltaScaled U δ δ₁ hx hSt hN hRhoLeTheta hβ hX s hULower hUUpper hRBound hEvalRZero
    hD0 hDLeHTheta hONonneg hoLeInvSqrt hrn heq hDeltaNonneg hδ1 hDeltaOneNonneg hDeltaLeOne2 hNuNonneg hNuSqLe hScaleBoundAux he1 hEqOneLower hEPrimeLower hETwoLogLower
  have hStF := hSt.mono hx (le_trans (le_max_left cF cS) (le_max_left _ _)) le_rfl le_rfl
  obtain ⟨hScaleOk, -, -, hTLo, hLoLeY, hScaleBound, hRadius, hSumLe, hThetaLeT, -⟩ := hcF hx hStF
  have hStS := hSt.mono hx (le_trans (le_max_right cF cS) (le_max_left _ _))
    (le_trans (le_max_right offset15 scaleThreshold) (le_max_left _ 100)) le_rfl
  obtain ⟨hsup, -⟩ := hScaleSpec hx hStS hN.hKZeroNonpos hX hrn (le_refl (sc.T ^ (1 / 1000 : ℝ)))
  set c := max (max cF cS) (ceMinBound offset15 baseConst5 C₁ C₂ C₃ C₄) with hcEq
  have hHundredLeC : 100 ≤ c := le_trans (by unfold ceMinBound; omega) (le_max_right _ _)
  set coeffBound : ℝ := ((⌈|baseConst5| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1 : ℕ) : ℝ) with hCoeffBoundDef
  have hAbsSumLe : |baseConst5| + |C₁| + |C₂| + |C₃| + |C₄| ≤ coeffBound := by
    rw [hCoeffBoundDef]; push_cast; linarith [Nat.le_ceil (|baseConst5| + |C₁| + |C₂| + |C₃| + |C₄|)]
  have hOneLeAbsBound : 1 ≤ coeffBound := by rw [hCoeffBoundDef]; exact_mod_cast Nat.le_add_left 1 _
  have hCoeffSqLeC : 4 * coeffBound ^ 2 + 100 ≤ (c : ℝ) := by
    have h2 : ((ceMinBound offset15 baseConst5 C₁ C₂ C₃ C₄ : ℕ) : ℝ) ≤ c := by exact_mod_cast le_max_right _ _
    rw [hCoeffBoundDef]; unfold ceMinBound at h2; push_cast at h2 ⊢; linarith [Nat.cast_nonneg (α := ℝ) offset15]
  have hBaseConstLeCoeffBound : |baseConst5| ≤ coeffBound := by linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₁ : |C₁| ≤ coeffBound := by linarith [abs_nonneg baseConst5, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₂ : |C₂| ≤ coeffBound := by linarith [abs_nonneg baseConst5, abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄]
  have hAbsCThreeLe : |C₃| ≤ coeffBound := by linarith [abs_nonneg baseConst5, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₄]
  have hAbsCFourLe : |C₄| ≤ coeffBound := by linarith [abs_nonneg baseConst5, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃]
  have hHundredLeT : (100 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hScaleOk.1
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hBoundPos : 0 < bound12 := by linarith [hSt.hScaleLower5]
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hSt.hScaleLower5, hSt.hScaleBoundLeTheta]
  have hEtaScalePowLeOne : η * bound12 ^ 100 ≤ 1 := by
    have h1 := hSt.etaLe
    rw [Real.rpow_neg hBoundPos.le, Real.rpow_natCast] at h1
    have hp : 0 < bound12 ^ (max (max offset15 scaleThreshold) 100) := by positivity
    have h3 : η * bound12 ^ (max (max offset15 scaleThreshold) 100) ≤ 1 := by
      calc η * bound12 ^ (max (max offset15 scaleThreshold) 100) ≤ (bound12 ^ (max (max offset15 scaleThreshold) 100))⁻¹ * bound12 ^ (max (max offset15 scaleThreshold) 100) :=
            mul_le_mul_of_nonneg_right h1 hp.le
        _ = 1 := inv_mul_cancel₀ hp.ne'
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hSt.hScaleLower5]) (le_max_right _ _))
      hSt.etaPos.le) h3
  have b : ParameterRegime3.Base sc.T h sc.Y bound12 Θ η (sc.T ^ (1 / 100000 : ℝ)) c coeffBound sc.n :=
    { hundred_le_T := hHundredLeT, hSDef2 := rfl
      hPowLeH := le_trans (pow_le_pow_right₀ hOneLeT hHundredLeC) hSt.scale9.hPowLeH
      hScaledLe9 := hTLo.trans hLoLeY, hScaleLower5 := hSt.hScaleLower5, hScaleBoundLeTheta := hSt.hScaleBoundLeTheta
      hThetaPowLeS := le_trans (pow_le_pow_right₀ hOneLeTheta (le_max_right _ _)) (by convert hThetaLeT using 2; norm_num)
      cn := hSt.hLogHTLeN, hSymm := hSt.hSymm, hCLarge4 := hCoeffSqLeC, hOneLeK9 := hOneLeAbsBound, hNBound5 := hSt.step.hNBound5, etaPos := hSt.etaPos
      hEtaScaleBound := hEtaScalePowLeOne, hInvSqrtTLeEta := hScaleBound.rpowEq }
  have hTenLeC : ((10 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast hHundredLeC
    push_cast; linarith
  have hTwentyLeC : ((20 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast hHundredLeC
    push_cast; linarith
  have hBaseConstLeC : (offset15 : ℝ) ≤ c := by exact_mod_cast (le_trans (by unfold ceMinBound; omega) (le_max_right _ _) : offset15 ≤ c)
  have hRCastLeN : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hRhoNonneg : (0 : ℝ) ≤ segmentDegree β r := Nat.cast_nonneg _
  have hρ : ((shiftedLevelCount β r : ℕ) : ℝ) = (segmentDegree β r : ℝ) + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hOneLeCard : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hM' : (Fintype.card (GridParameters Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1) := by
    simp only [GridParameters, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hCardNamesLeTheta : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ Θ := by exact_mod_cast hSt.step.names
  have hMM' : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (GridParameters Φ β r) : ℝ) := by
    rw [hM']; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hCardStepLeTheta : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Θ := hMM'.trans hCardNamesLeTheta
  have hLogTwoLower : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hEqMulLogTwoNonneg : (0 : ℝ) ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hOLeOne : o ≤ 1 := hoLeInvSqrt.trans (Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num))
  obtain ⟨hSBound, hS₁, hRhoIneq, hRhoAux⟩ := b.scaled_sqrt_and_rho_bounds hRBound hEvalRZero hONonneg hOLeOne hRhoNonneg hRhoLeTheta hr1 hRCastLeN hOneLeCard hCardStepLeTheta hEqMulLogTwoNonneg heq hBaseConstLeCoeffBound hρ

  set A := scaledHeight2 h * shiftedLevelCount β r * (baseConst5 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * (eq * Real.log 2) + 1) *
      Real.log sc.T) * (segmentDegree β r + 1) + baseConst5 * Real.sqrt (segmentDegree β r + 1) * (o + 1)) + 2 with hADef
  have hALe : A ≤ 7 / 5 * h * ((shiftedLevelCount β r : ℕ) : ℝ) * (12 * coeffBound * Θ ^ 4) + 2 := by
    have h0 : 0 ≤ scaledHeight2 h * ((shiftedLevelCount β r : ℕ) : ℝ) :=
      mul_nonneg (by unfold scaledHeight2; linarith [b.one_le_h]) (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left hSBound h0
    rw [hADef]; unfold scaledHeight2 at this ⊢; linarith
  obtain ⟨witness6, hCeilMulLambdaLe⟩ := b.eventually_ceil_mul_lambda_le hRhoIneq hRhoAux hALe
  have hIntermediateBound := b.rho_sq_mul_defect_le hRhoIneq hRhoAux hRhoNonneg hRhoLeTheta hD0 hDLeHTheta
  have hCastTwoPow : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := fun k => by push_cast; rfl
  have hLogTwoPow : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := fun k => by rw [hCastTwoPow, Real.log_pow]
  have hSuccLeTwoPow : (segmentDegree β r : ℝ) + 1 ≤ (2 : ℝ) ^ segmentDegree β r := by
    have : segmentDegree β r + 1 ≤ 2 ^ segmentDegree β r := (segmentDegree β r).lt_two_pow_self
    exact_mod_cast this
  have h4 : (4 : ℝ) ^ segmentDegree β r = 2 ^ (2 * segmentDegree β r) := by rw [pow_mul]; norm_num
  have hq : (4 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * ((2 ^ e' : ℕ) : ℝ) ≤ ((2 ^ eq : ℕ) : ℝ) := by
    rw [hCastTwoPow, hCastTwoPow, h4]
    have hPowerEstimate := b.T_pow_le_two_pow hTenLeC
    calc (2 : ℝ) ^ (2 * segmentDegree β r) * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * 2 ^ e'
        ≤ 2 ^ (2 * segmentDegree β r) * 2 ^ segmentDegree β r * 2 ^ (2 * sc.n) * 2 ^ e' := by gcongr
      _ = 2 ^ (2 * segmentDegree β r + segmentDegree β r + 2 * sc.n + e') := by rw [pow_add, pow_add, pow_add]
      _ ≤ 2 ^ eq := pow_le_pow_right₀ (by norm_num) (by omega)
  have hTPowLeTwoPow : sc.T ^ baseConst5 ≤ ((2 ^ e' : ℕ) : ℝ) := by rw [hCastTwoPow]; exact b.rpow_le_two_pow_of_abs_le hBaseConstLeCoeffBound (by omega)
  have hz : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ eq * Real.log 2 := (hLogTwoPow eq).le
  have hn2 : 2 ≤ sc.n := hSt.step.hNBound5
  have hFourLeEq : (4 : ℝ) ≤ eq := by exact_mod_cast (by omega : 4 ≤ eq)
  have hOneLeEqLogTwo : (1 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul hFourLeEq hLogTwoLower (by norm_num) (by positivity)
    linarith
  have hLogExpLeLogTwoPow : (r : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₂ : ℕ) : ℝ) := by
    rw [hLogTwoPow]; exact hETwoLogLower
  have hq₂ : (4 : ℝ) ^ segmentDegree β r * sc.T ^ offset15 * ((2 ^ e₂ : ℕ) : ℝ) ≤ ((2 ^ eq₁ : ℕ) : ℝ) := by
    rw [hCastTwoPow, hCastTwoPow, h4]
    have hc := b.T_pow_le_two_pow hBaseConstLeC
    calc (2 : ℝ) ^ (2 * segmentDegree β r) * sc.T ^ offset15 * 2 ^ e₂ ≤ 2 ^ (2 * segmentDegree β r) * 2 ^ (2 * sc.n) * 2 ^ e₂ := by
          gcongr
      _ = 2 ^ (2 * segmentDegree β r + 2 * sc.n + e₂) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ eq₁ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hTwoPowMulTPowLe : ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 20 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    rw [hCastTwoPow, hCastTwoPow]
    have hTPowEstimate := b.T_pow_le_two_pow hTwentyLeC
    calc (2 : ℝ) ^ e₂ * sc.T ^ 20 ≤ 2 ^ e₂ * 2 ^ (2 * sc.n) := by gcongr
      _ = 2 ^ (e₂ + 2 * sc.n) := by rw [pow_add]
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hP1, hP2⟩ := b.mul_le_rpow_thousandth (Nat.cast_nonneg (Fintype.card (GridParameters Φ β r))) hCardNamesLeTheta hEqMulLogTwoNonneg heq
  have hLogProdLeThousandth : Real.log (∏ _x : GridParameters Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hLogTwoPow]; exact hP1
  have hLogProdLe : Real.log (∏ _x : GridParameters Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hLogTwoPow]; exact hP2
  obtain ⟨hN1, hN2, hNCubeLe, hNFourth, hPowerBound, hNLe, hPowAux⟩ := b.width_params_exist hULower hUUpper heq hCardNamesLeTheta
  have hScaleParams : ScaleConditions2 offset15 bound12 w sc h η β r Φ k₀ (eq * Real.log 2) (3 * sc.n * Real.log sc.Y) U
      (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ)) (r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
      δ δ₁ o (sc.T ^ (-(1 / 2 : ℝ))) (sc.T ^ (1 / 100 : ℝ)) :=
    { env := ScaleBounds7.mono (le_trans (le_max_left _ _) (le_max_left _ _)) hScaleBound
      hSizeLeTheta := hRhoLeTheta, valLeOne := heq, scaled_bound_le := hX, hInvBetaLeTheta := hβ, r_le := hrn, exists_good_modulus := hsup
      hRadiusLeLo := le_rfl, hRadiusLe4 := hN1, hUAddLogLeUS := hN2, hUSLe := le_rfl, hULower8 := hNCubeLe, log_h_le_log_mul := hNFourth
      hRadiusAddLeUS := hPowerBound, card_le := hNLe, hLeThetaSq := hPowAux, firstNonneg := hDeltaNonneg, deltaNonneg := hDeltaOneNonneg
      oNonneg := hONonneg, eNonneg2 := Real.rpow_nonneg hTPos.le _, lambdaNonneg := Real.rpow_nonneg hTPos.le _ }
  have H := fun ε : ℝ => hM (q' := 2 ^ e') (Θ := bound12) (q₂ := 2 ^ e₂) (ε := ε) (scaleR := h * sc.T ^ 2) (S₁ := sc.T)
    (deltaR := sc.T⁻¹) (z := eq * Real.log 2) (R₀ := ⌈A⌉₊)
    hN hScaleOk s hq hTPowLeTwoPow hRadius hz hOneLeEqLogTwo (Nat.le_ceil _) hCeilMulLambdaLe hS₁ hIntermediateBound hRBound hOneLeT hScaleParams (by linarith)
    hLogExpLeLogTwoPow hq₂ hTwoPowMulTPowLe hLogProdLeThousandth hLogProdLe
  obtain ⟨hWAux, hCongr, hBaseSpec, -, hInd⟩ := H 0
  have hDigitSevenLeNine : PrimePowerApproximation.lowDigitSum sc 7 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hDigitEightLeNine : PrimePowerApproximation.lowDigitSum sc 8 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hDigitSevenNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 7 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg hTPos.le _
  have hDigitEightNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 8 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg hTPos.le _
  have hDigitNineNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg hTPos.le _
  have hThetaPowDigitNineLeEta : Θ ^ 100 * PrimePowerApproximation.lowDigitSum sc 9 ≤ η :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeTheta (le_max_right _ _)) hDigitNineNonneg) hSumLe
  have hCeilZeroOrOneLe : ((⌈A⌉₊ : ℕ) : ℝ) = 0 ∨ 1 ≤ ((⌈A⌉₊ : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos ⌈A⌉₊ with h0 | h0
    · left; rw [h0]; simp
    · right; exact_mod_cast h0
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hApproxBound := b.integratedScore (a := scaledHeight2 h) (C₃ := C₃) rfl hRhoIneq hRhoAux hM' hOneLeCard hNuNonneg hNuSqLe hONonneg hOLeOne hRhoNonneg hRhoLeTheta hCeilZeroOrOneLe witness6 hCeilMulLambdaLe hC₁
  have hrange := b.normalized_radius_add_error_le_pow (a := scaledHeight2 h) rfl hRhoIneq hRhoAux witness6 hRhoNonneg hRhoLeTheta hONonneg hOLeOne hC₁
  have hRhoEstimate2 := b.error_sum_le_theta_mul (a := scaledHeight2 h) rfl hRhoIneq hRhoNonneg hRhoLeTheta hONonneg hC₁
  have hCSecondBound := b.coeff_log_add_le_three_theta hC₂ hRhoLeTheta
  have hSevenEstimate := b.error_terms_le_sqrt_eta hC₂ hThetaPowDigitNineLeEta hDigitSevenLeNine hDigitSevenNonneg hr0 hRCastLeN hRhoNonneg hRhoLeTheta hONonneg hoLeInvSqrt
  have hEightEstimate := b.wide_error_terms_le_sqrt_eta hAbsCFourLe hThetaPowDigitNineLeEta hDigitEightLeNine hDigitEightNonneg hr0 hRCastLeN hRhoNonneg hRhoLeTheta hONonneg hoLeInvSqrt
  refine ⟨{ u := threePointCombination h (2 ^ e') ⌈A⌉₊ (stackScaledComap (β := β) s.y)
            rat := pathApprox_mono hWAux hrange (by linarith only [hApproxBound]) hRhoEstimate2
            mod := asympMonotone_mono hCongr le_rfl (b.two_div_le_inv_T (a := scaledHeight2 h) rfl hRhoIneq)
            abv := dominance_mono_upper_error (by linarith only [hCSecondBound]) (by linarith only [hSevenEstimate]) hBaseSpec
            upper := fun ζ hζ => le_mono_error2 (hInd ζ hζ) (mul_le_mul_of_nonneg_right
              (by unfold ZeroEstimates.hKBound6; linarith only [hEightEstimate]) (Real.sqrt_nonneg _)) }, ?_⟩
  intro hlo ζ hζ ε hε0 hEpsBound hApproxDist J'
  have hStepsWithinBounds : ∀ α, (stepFamily α).withinBounds r k₀ (logTwoIndex η) := fun α => withinBounds_of_stepped_le_excess hN (s.scaleBound2 α) (s.depthBound α) (s.componentBound α)
  have hLogTwoNonneg : 0 ≤ Real.log 2 := by linarith
  have hMulLogTwoLe : (e' : ℝ) * Real.log 2 ≤ eq * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : e' ≤ eq)) hLogTwoNonneg
  obtain ⟨hEqLogTwoLe, hEqLogTwoAux⟩ := b.scale_add_log_two_le_rpow heq
  have hThreeNLogYLeLogPow : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ eq : ℕ) : ℝ) := by rw [hLogTwoPow]; linarith
  have hLogTwoPowLe : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hLogTwoPow]; exact hEqLogTwoLe
  have h2n : (0 : ℝ) ≤ 2 * (sc.n : ℝ) * Real.log 2 := by positivity
  have hThreeNLogYLeLogShift : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [hLogTwoPow]; push_cast; linarith
  have hLogShiftLe : Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hLogTwoPow]; push_cast; linarith
  have hTwoPowMulTLeShift : ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [hCastTwoPow, hCastTwoPow, pow_add]
    exact mul_le_mul_of_nonneg_left (b.T_pow_le_two_pow hTenLeC) (by positivity)
  set J : ∀ α, w.VanishingWeights sc (2 ^ eq) ((stepFamily α).toBoundedStep h η) := fun α =>
    Classical.choice ((hsup _ (hStepsWithinBounds α)).1 (2 ^ eq) hThreeNLogYLeLogPow hLogTwoPowLe) with hIndexJ
  have hnα : ∀ α, ControlledApprox (ζ α).toStructuralData (J α).toRationalApproximantFamily.toStructuralData (2 / sc.T) := by
    intro α
    obtain ⟨hApproxSpec, hApproxAux, -⟩ := PrimePowerApproximation.exists_regular_of_approximant hScaleOk hLogTwoPowLe (J α)
    rw [← hApproxAux]
    exact PrimePowerApproximation.regular_families_close hTwoPowMulTLeShift hLogShiftLe (Classical.choice ((hsup _ (hStepsWithinBounds α)).1 (2 ^ (eq + 2 * sc.n)) hThreeNLogYLeLogShift hLogShiftLe)) (ζ α) hApproxSpec
  have hpi := ControlledApprox.stack hnα
  have hsq : Real.sqrt (∑ _α : Φ × Fin (r + 1), (2 / sc.T) ^ 2) =
      2 / sc.T * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (by positivity), mul_comm]
  have hGradedFamilySpec : ControlledApprox s.y (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)
      ((ε + 2 / sc.T) * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := by
    intro X hX
    have h1 := hApproxDist X hX
    have h2 := hpi X hX
    rw [hsq] at h2
    rw [add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have hTenYPowTLe : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * ((2 ^ e' : ℕ) : ℝ) := by
    rw [hCastTwoPow]; exact b.ten_mul_Y_pow_le hSt.scale9.hLowScale hlo
  have hfin := (H (ε + 2 / sc.T)).2.2.2.1 hThreeNLogYLeLogPow hTenYPowTLe J hGradedFamilySpec J'
  have hm : 1 ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) := Real.one_le_sqrt.mpr (hOneLeCard.trans hMM')
  have hAbsCThreeLeSum : |C₃| ≤ 9 * |C₁| + |C₃| + 2 := by linarith [abs_nonneg C₁]
  have hFinalEstimate := b.combined_error_le_mul_add_sqrt (a := scaledHeight2 h) (ρ := (shiftedLevelCount β r : ℝ)) hAbsCThreeLe hThetaPowDigitNineLeEta hDigitSevenLeNine hDigitSevenNonneg hr0 hRCastLeN hRhoNonneg hRhoLeTheta hONonneg hoLeInvSqrt rfl hRhoIneq hε0 hm hAbsCThreeLeSum
  exact fun X hX => (hfin X hX).trans hFinalEstimate

end ZetaTheory.SieveParams.Sieve
