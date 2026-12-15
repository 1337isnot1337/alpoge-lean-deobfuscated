/- Reading edition
States that the three-point combination of a lifted state dominates the valuation with
weakened logarithmic window and error, and proves it by combining approximation and
auxiliary estimates.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WideScaleApproximationStatement
public import P.Zeta.W.WeightProfileSupportBounds
public import P.Zeta.W.WidePreimageMonotonicity
public import P.Zeta.W.WittInputsUnderCoordinateSetoid
public import P.Zeta.F.FilteredShiftedStacks
public import P.Zeta.P.PushedComparisonTransfer
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.N.NestedModulusComparison
public import P.Zeta.S.ShearCarryApproximationEstimates
public import P.Zeta.D.DominatedWindowModuli
public import P.Zeta.T.TransferHelperMonotonicityLemmas
public import P.Zeta.W.WidePreimageComparison
public import P.Zeta.T.ThreePointCombinationMonotonicity
public import P.Zeta.F.FilteredShiftedRadiusMonotone
public import P.Zeta.P.PeakWindowOffsetEstimates
public import P.Zeta.A.ApproximationErrorBudgetPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

variable {w : ZeroEstimates.Setup2}

def wideDominationClaim : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e scaleR S₁ deltaR z : ℝ} {R₀ : ℕ} {Θ radius3 US zc : ℝ},
    ParameterSet h η β r k₀ → PrimePowerApproximation.isAdmissible2 sc →
    ∀ s : DefectVanishesOn.BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    TransferCertificate.ApproxRegime scaleR S₁ deltaR → Real.log q ≤ z → 1 ≤ z →
    scaledHeight2 h * shiftedLevelCount β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) + C * Real.sqrt (segmentDegree β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * shiftedLevelCount β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) ≤ S₁ → shiftedLevelCount β r * (segmentDegree β r + 1) ^ 2 * D ≤ scaleR / 10 ^ 10 →
    ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    PrimePowerApproximation.UniformStackApproximation sc (fun x : GridParameters Φ β r => (liftedStepFamily (β := β) h η stepFamily x).toBoundedStep h η)
      (threePointCombination h q' R₀ (stackScaledComap (β := β) s.y)) lo (U - C * Real.log sc.T - 2 * segmentDegree β r)
      (δ + C * PrimePowerApproximation.lowDigitSum sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (segmentDegree β r + 1) * o + C * deltaR)

theorem wide_domination : wideDominationClaim := by
  obtain ⟨cI, exponent, hI⟩ := wide_scale_approx
  obtain ⟨actionConstant, hAction⟩ := ModulusBounds3.exists_filtered_shifted
  obtain ⟨C1, hConstantBound, hResult⟩ := ModulusBounds3.exists_const_witt_inputs
  refine ⟨cI + actionConstant + 4000, 100 + 10 * |exponent| + 20 * C1, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e scaleR S₁ deltaR z R₀ Θ radius3 US zc
    hN hT s hqScaledLe hqAux11 hRadiusLe7 hqz hz hR₀ hScaleBound35 hS₁ hD scaleData hU
  unfold PrimePowerApproximation.UniformStackApproximation
  intro Q _ hQq hQSpec J
  rcases isEmpty_or_nonempty (GridParameters Φ β r) with hE | hNe
  · refine TransferCertificate.le_mono_error2 (ScaleLemmas3.le_coord_shift_zero_of_is_empty _ _) ?_
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
  obtain ⟨x₀⟩ := hNe
  have env := scaleData.env
  have hHundredLeTenPowFiveThousand : (100 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hHundredLeT : (100 : ℝ) ≤ sc.T := hHundredLeTenPowFiveThousand.trans hT.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  clear hHundredLeTenPowFiveThousand
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hFourThousandLeSum : 4000 ≤ cI + actionConstant + 4000 := by omega
  have hAbsExponentNonneg := abs_nonneg exponent
  have hExponentLeCombined : exponent ≤ 100 + 10 * |exponent| + 20 * C1 := by have := le_abs_self exponent; linarith
  have hCOneLeSum : C1 ≤ 100 + 10 * |exponent| + 20 * C1 := by linarith
  have hTwentyLeCombined : (20 : ℝ) ≤ 100 + 10 * |exponent| + 20 * C1 := by linarith
  have hr1 : 1 ≤ r := hN.one_le_r
  have hrr' : r ≤ segmentDegree β r := by
    have hβ := hN.betaPos
    have hβ' := hN.beta_le_one_twentieth
    have hle : (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]
      have h1 : (r : ℝ) * β ≤ r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (Nat.cast_nonneg r)
      have h2 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    have := hle.trans (Nat.le_ceil _)
    unfold segmentDegree
    exact_mod_cast this
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by
    have : (1 : ℝ) ≤ segmentDegree β r := by exact_mod_cast (hr1.trans hrr')
    exact this.trans scaleData.hSizeLeTheta
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta (by omega)).trans env.powerBound2
  have hWeightLeThreeTheta : (shiftedLevelCount β r : ℝ) ≤ 3 * Θ := by
    unfold shiftedLevelCount
    push_cast
    have h1 : (segmentDegree β r : ℝ) ≤ Θ := scaleData.hSizeLeTheta
    have h2 : (r : ℝ) ≤ segmentDegree β r := by exact_mod_cast hrr'
    linarith
  have hThreeThetaLeT : 3 * Θ ≤ sc.T := by
    rcases le_or_gt Θ 3 with h3 | h3
    · linarith only [h3, hHundredLeT]
    · nlinarith only [h3, hThetaSqLeT]
  have hOneLeRhoCast : (1 : ℝ) ≤ shiftedLevelCount β r := by
    have : 1 ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; omega
    exact_mod_cast this
  have hBaseAddTwoRLeT : (segmentDegree β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have : (segmentDegree β r : ℝ) + 2 * r = shiftedLevelCount β r := by unfold shiftedLevelCount; push_cast; ring
    push_cast
    linarith
  have hTSqLeH : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ hOneLeT (by omega)).trans env.threshold_le_half
  have hHPos : 0 < h := hN.h_pos
  have hWeightedScalePos : 0 < scaledHeight2 h * shiftedLevelCount β r := by unfold scaledHeight2; positivity
  have hTSqLeWeightedScale : sc.T ^ 2 ≤ scaledHeight2 h * shiftedLevelCount β r := by
    unfold scaledHeight2
    nlinarith only [hTSqLeH, mul_le_mul_of_nonneg_left hOneLeRhoCast hHPos.le, hHPos]
  have hTLeWeightedScale : sc.T ≤ scaledHeight2 h * shiftedLevelCount β r := by nlinarith only [hTSqLeWeightedScale, hOneLeT]
  have hLowDigitSumNonneg : ∀ k, 0 ≤ PrimePowerApproximation.lowDigitSum sc k := fun k => by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hcard : (Fintype.card (GridParameters Φ β r) : ℝ) =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((segmentDegree β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (segmentDegree β r + 1)), Fintype.card_fin]
    push_cast
    ring
  have hOneLeCardParams : (1 : ℝ) ≤ Fintype.card (GridParameters Φ β r) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hOneLeCardParams
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((segmentDegree β r : ℝ) + 1) =
      Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hCardParamsLeTRoot : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    scaleData.card_le.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  have hUNonneg : 0 ≤ U := by
    have := scaleData.hULower8
    have : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hUS : U ≤ US := by have := scaleData.hUAddLogLeUS; linarith
  have hRadiusLeLo2 : radius3 ≤ lo := scaleData.hRadiusLeLo
  obtain ⟨qMaximizer, -, hxm⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨x₀, Finset.mem_univ _⟩ Q
  have hQLeSup : ∀ x, Q x ≤ Finset.univ.sup Q := fun x => Finset.le_sup (Finset.mem_univ x)
  have hM1 : 1 ≤ Finset.univ.sup Q := (Nat.one_le_iff_ne_zero.2 (NeZero.ne (Q x₀))).trans (hQLeSup x₀)
  have hLogSupQUpper : Real.log (Finset.univ.sup Q : ℕ) ≤ U - 20 * Real.log sc.T - 2 * segmentDegree β r := by
    rw [hxm]
    have := (hQSpec qMaximizer).2
    linarith only [this, mul_nonneg (sub_nonneg.2 hTwentyLeCombined) hLogTNonneg]
  obtain ⟨Q₀, modulus, hQZeroPos2, hModulusPos, hLeCeil, hQZeroSpec, hQZeroScaledLe, hQZeroAux2, hLogUpper⟩ :=
    ModulusBounds3.exists_moduli_with_growth_bounds hFourThousandLeSum hN scaleData hqz hz hM1 hLogSupQUpper
  have : NeZero Q₀ := ⟨hQZeroPos2.ne'⟩
  have : NeZero modulus := ⟨hModulusPos.ne'⟩
  have hT4Ge : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT
  have hPowFourLeTen : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hQPointPos : ∀ x, (0 : ℝ) < Q x := fun x => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q x))
  have hQMulTFourLe : ∀ x, (Q x : ℝ) * sc.T ^ 4 ≤ Q₀ := fun x =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQLeSup x) (by positivity)).trans hLeCeil
  have hQPrimeTPowFourLeQ : ∀ x, (q' : ℝ) * sc.T ^ 4 ≤ Q x := fun x =>
    (mul_le_mul_of_nonneg_left hPowFourLeTen hqPrimePos.le).trans (hQq x)
  have hQLeQZero3 : ∀ x, (Q x : ℝ) ≤ Q₀ := fun x => by nlinarith only [hQMulTFourLe x, hQPointPos x, hT4Ge]
  have hQPrimeTPowFourLeQZero : (q' : ℝ) * sc.T ^ 4 ≤ Q₀ := (hQPrimeTPowFourLeQ x₀).trans (hQLeQZero3 x₀)
  have hfac : (1 : ℝ) ≤ 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 := by
    have h4 : (1 : ℝ) ≤ 4 ^ segmentDegree β r := one_le_pow₀ (by norm_num)
    have hr : (1 : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ _)]
    have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
    have hOneLeFactor : (1 : ℝ) ≤ 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le h4 hr
    exact one_le_mul_of_one_le_of_one_le hOneLeFactor hOneLeTPowTen
  have hQZeroCastPos : (0 : ℝ) < Q₀ := by exact_mod_cast hQZeroPos2
  have hQZeroLe : (Q₀ : ℝ) ≤ modulus := by nlinarith only [hQZeroScaledLe, hfac, hQZeroCastPos]
  have hLoLeLogQZero : lo ≤ Real.log Q₀ := (hQSpec x₀).1.trans (Real.log_le_log (hQPointPos x₀) (hQLeQZero3 x₀))
  have hLogQZeroLeLogModulus : Real.log Q₀ ≤ Real.log modulus := Real.log_le_log hQZeroCastPos hQZeroLe
  have hLoLeLogModulus : lo ≤ Real.log modulus := hLoLeLogQZero.trans hLogQZeroLeLogModulus
  have hLogQZeroNonneg : 0 ≤ Real.log Q₀ := Real.log_nonneg (by exact_mod_cast hQZeroPos2)
  have hLogModulusNonneg : 0 ≤ Real.log modulus := hLogQZeroNonneg.trans hLogQZeroLeLogModulus
  have hLogConstProd : ∀ N : ℕ, Real.log (∏ _x : GridParameters Φ β r, (N : ℝ)) =
      Fintype.card (GridParameters Φ β r) * Real.log N := by
    intro N
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hLogModulusProdLeSqrtT : Real.log (∏ _x : GridParameters Φ β r, (modulus : ℝ)) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [hLogConstProd]
    calc (Fintype.card (GridParameters Φ β r) : ℝ) * Real.log modulus
        ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul scaleData.card_le (hLogUpper.trans hUT) hLogModulusNonneg (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add hTPos _ _).symm
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hLogProdSumBound : Real.log (∏ _x : GridParameters Φ β r, (Q₀ : ℝ)) + Real.log (∏ _x : GridParameters Φ β r, (modulus : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [hLogConstProd, hLogConstProd]
    have h2 : Real.log Q₀ + Real.log modulus ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    calc (Fintype.card (GridParameters Φ β r) : ℝ) * Real.log Q₀ + Fintype.card (GridParameters Φ β r) * Real.log modulus
        = (Fintype.card (GridParameters Φ β r) : ℝ) * (Real.log Q₀ + Real.log modulus) := by ring
      _ ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul scaleData.card_le h2 (by linarith) (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add hTPos _ _).symm
      _ ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hScaledQPrimeLeQ : (3 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := by
    refine le_trans ?_ hqScaledLe
    have hThreePowLeFourPow : (3 : ℝ) ^ segmentDegree β r ≤ 4 ^ segmentDegree β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by positivity
    calc (3 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4
        ≤ 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hThreePowLeFourPow hr0) hqPrimePos.le) hPowFourLeTen
            (by positivity) (by positivity)
      _ = 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * q' := by ring
  have hStepFamilyWithinBounds : ∀ α, (stepFamily α).withinBounds r k₀ (logTwoIndex η) := fun α =>
    ScaleLemmas3.within_bounds_of_le_and_step_decay hr1 (RampProfileBounds.withinBounds_roundingExcess hN _) (s.scaleBound2 α) (s.depthBound α)
  let weights : ∀ α, w.VanishingWeights sc modulus ((stepFamily α).toBoundedStep h η) := fun α =>
    Classical.choice ((scaleData.exists_good_modulus (stepFamily α) (hStepFamilyWithinBounds α)).1 modulus (hRadiusLeLo2.trans hLoLeLogModulus) (hLogUpper.trans hUS))
  let J₀ : ∀ x : GridParameters Φ β r, w.VanishingWeights sc Q₀ ((liftedStepFamily (β := β) h η stepFamily x).toBoundedStep h η) := fun x =>
    Classical.choice ((scaleData.exists_good_modulus _ (withinBounds_liftedProfile hN (hStepFamilyWithinBounds x.1) (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₀
      (hRadiusLeLo2.trans hLoLeLogQZero) ((hLogQZeroLeLogModulus.trans hLogUpper).trans hUS))
  have hDeltaNonneg : 0 ≤ δ := scaleData.firstNonneg
  have hA := s.abv (fun _ => modulus) (fun _ => hQZeroAux2) (fun _ => ⟨hLoLeLogModulus, hLogUpper⟩) weights
  have hW := WidePreimageComparison.ceil_sixty_mul_div_beta_bounds (β := β) (mul_nonneg hDeltaNonneg (Real.sqrt_nonneg _)) hA
  have hTransferWeight := TransferCertificate.le_smul hW (shiftedLevelCount β r : ℝ≥0)
  have hMod := ModulusBounds3.asympMonotone_widePreimage (S := sc.T ^ (1 / 2 : ℝ)) hT weights hCardParamsLeTRoot (hLogUpper.trans hUT)
    (by rw [← hLogConstProd]; exact hLogModulusProdLeSqrtT)
  have hModBound := TransferCertificate.asympMonotone_smul3 (shiftedLevelCount β r : ℝ≥0) hMod
  have hThreeStackBounds : ∀ i : Fin 3, Le liftAdd
      (coordinateSetoid (β := β) (some (threePoints i)) Q₀ (stackScaledComap (β := β) (StructuralData.stack fun α => (weights α).toRationalApproximantFamily.toStructuralData)))
      (coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) s.y))
      (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((segmentDegree β r : ℝ) + 1) +
        PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)) +
        8 * hKBound6 (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) + PrimePowerApproximation.lowDigitSum sc 5) := by
    intro i
    have hWitness : ∀ u : ℤ, some (threePoints i) = some u → |u| ≤ 2 := by
      intro u hu
      rw [Option.some.injEq] at hu
      subst hu
      fin_cases i <;> simp [threePoints]
    have hE := GradedFlag.pushed_le_of_le (Φ := Φ × Fin (r + 1)) (r := segmentDegree β r) (Q := fun _ => modulus)
      (q := fun _ => q) (Q' := fun _ => Q₀) (q' := fun _ => q') hT (some (threePoints i)) hWitness (2 * r : ℝ≥0)
      hBaseAddTwoRLeT _ _ hTransferWeight hModBound hLogModulusProdLeSqrtT (fun _ => hQPrimeTPowFourLeQZero) (fun _ _ => hScaledQPrimeLeQ) hLogProdSumBound hCardParamsLeTRoot
    have h2 := TransferCertificate.le_smul hE ((shiftedLevelCount β r : ℝ≥0)⁻¹)
    refine TransferCertificate.le_mono_error2 h2 ?_
    rw [NNReal.coe_inv]
    have hx : (0 : ℝ) < ((shiftedLevelCount β r : ℝ≥0) : ℝ) := by push_cast; linarith
    have hx1 : (1 : ℝ) ≤ ((shiftedLevelCount β r : ℝ≥0) : ℝ) := by push_cast; exact hOneLeRhoCast
    generalize ((shiftedLevelCount β r : ℝ≥0) : ℝ) = X at hx hx1 ⊢
    have hXNeZero : X ≠ 0 := hx.ne'
    rw [mul_add, mul_add, mul_add, inv_mul_cancel_left₀ hXNeZero, inv_mul_cancel_left₀ hXNeZero, mul_assoc X 8,
      inv_mul_cancel_left₀ hXNeZero]
    have : X⁻¹ * PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
      calc X⁻¹ * PrimePowerApproximation.lowDigitSum sc 5 ≤ 1 * PrimePowerApproximation.lowDigitSum sc 5 :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hx1) (hLowDigitSumNonneg 5)
        _ = PrimePowerApproximation.lowDigitSum sc 5 := one_mul _
    linarith
  have hWeightedScaleNNRealPos : 0 < Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) := Real.toNNReal_pos.mpr hWeightedScalePos
  have hWeightedScaleCoe : ((Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ≥0) : ℝ) = scaledHeight2 h * shiftedLevelCount β r :=
    Real.coe_toNNReal _ hWeightedScalePos.le
  obtain ⟨R₀', hRZeroPrimeEq⟩ : ∃ n : ℕ, n = ⌈scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2⌉₊ + 2 := ⟨_, rfl⟩
  have hGSqNonneg : (0 : ℝ) ≤ sc.G ^ 2 := by positivity
  have hRZeroLower : scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [hRZeroPrimeEq]
    push_cast
    linarith [Nat.le_ceil (scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2)]
  have hRZeroLeGFour : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [hRZeroPrimeEq]
    push_cast
    have hc := Nat.ceil_lt_add_one (mul_nonneg hWeightedScalePos.le hGSqNonneg)
    have hOneLeHT : 1 ≤ h * sc.T := by nlinarith only [hTSqLeH, hOneLeT]
    have hG : (h * sc.T) ^ 2 ≤ sc.G := (pow_le_pow_right₀ hOneLeHT (by omega)).trans env.scaleCondition
    have hOneLeG : 1 ≤ sc.G := by nlinarith only [hG, hOneLeHT]
    have hWeightedScaleLeHTFactor : scaledHeight2 h * shiftedLevelCount β r ≤ 7 / 5 * (h * sc.T) := by
      unfold scaledHeight2
      linarith only [mul_le_mul_of_nonneg_left (hWeightLeThreeTheta.trans hThreeThetaLeT) hHPos.le]
    have hTLeHT : sc.T ≤ h * sc.T := by nlinarith only [hTSqLeH, hOneLeT]
    have hx : 100 ≤ h * sc.T := le_trans hHundredLeT hTLeHT
    have hx2 : 100 * (h * sc.T) ≤ (h * sc.T) ^ 2 := by nlinarith only [hx]
    have hGLeSq : sc.G ≤ sc.G ^ 2 := by nlinarith only [hOneLeG]
    have h3 : scaledHeight2 h * shiftedLevelCount β r + 3 ≤ sc.G ^ 2 := by linarith only [hWeightedScaleLeHTFactor, hG, hGLeSq, hx2, hx]
    have h4 := mul_le_mul_of_nonneg_right h3 hGSqNonneg
    have hOneLeGSq : 1 ≤ sc.G ^ 2 := le_trans hOneLeG hGLeSq
    linarith only [hc, h4, hOneLeGSq]
  have hONonneg : 0 ≤ o := scaleData.oNonneg
  have hDeltaRNonneg : 0 ≤ deltaR := by
    have h1 := hRadiusLe7.lo_le2
    have h2 : 0 < 1 / S₁ := one_div_pos.2 (lt_of_lt_of_le (by norm_num) hRadiusLe7.hBase3)
    linarith
  have hLowDigitSumLeAdd : PrimePowerApproximation.lowDigitSum sc 6 ≤ PrimePowerApproximation.lowDigitSum sc 6 + C1 * (Real.sqrt ((segmentDegree β r : ℝ) + 1) * o + deltaR) := by
    have : 0 ≤ C1 * (Real.sqrt ((segmentDegree β r : ℝ) + 1) * o + deltaR) := by positivity
    linarith
  have hWeightedErrorLe : C1 * (Real.sqrt ((segmentDegree β r : ℝ) + 1) * o + deltaR) ≤
      PrimePowerApproximation.lowDigitSum sc 6 + C1 * (Real.sqrt ((segmentDegree β r : ℝ) + 1) * o + deltaR) := by
    linarith [hLowDigitSumNonneg 6]
  have hZeroParameters : ScaleConditions2 actionConstant Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 :=
    ScaleConditions2.mono (by omega) (ScaleLemmas3.harmonic_balance_zero_errors scaleData)
  have hBalanceI : ScaleConditions2 cI Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 :=
    ScaleConditions2.mono (by omega) (ScaleLemmas3.harmonic_balance_zero_errors scaleData)
  have hWeightEstimate3 := hAction hN hZeroParameters (hLogUpper.trans hUS) ((hLogQZeroLeLogModulus.trans hLogUpper).trans hUS) weights
  have hThreeCases2 : ∀ i : Fin 3, HasUniformBoundedApproximation
      (coordinateSetoid (β := β) (some (threePoints i)) Q₀ (stackScaledComap (β := β) (StructuralData.stack fun α => (weights α).toRationalApproximantFamily.toStructuralData)))
      ((R₀' : ℝ) / ((Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ≥0) : ℝ))
      (PrimePowerApproximation.lowDigitSum sc 6 + C1 * (Real.sqrt ((segmentDegree β r : ℝ) + 1) * o + deltaR)) := by
    intro i
    refine ScaleLemmas3.witt_filtered_mono_error (FilteredShiftedMono.filteredShifted_mono_radius (hWeightEstimate3 i) ?_) hLowDigitSumLeAdd
    rw [hWeightedScaleCoe, le_div_iff₀ hWeightedScalePos]
    linarith
  have hWeightNonneg : (0 : ℝ) ≤ shiftedLevelCount β r := by positivity
  have hr0 : (0 : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by positivity
  have hWeightedLogProductBound : C1 * shiftedLevelCount β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
      (segmentDegree β r + 1) ≤ S₁ := by
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hS₁ ⊢
    have hS0 : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) hRadiusLe7.hBase3
    rcases le_or_gt 0 X with hX | hX
    · have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCOneLeSum hWeightNonneg) hX) hr0
      linarith
    · have hp : 0 ≤ C1 * shiftedLevelCount β r * (segmentDegree β r + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, hS0]
  have hResultApplied := hResult (q' := q') s.y hN hRadiusLe7 s.rat hqz hz hWeightedLogProductBound hD
  have hPointsProp : ∀ i : Fin 3, HasUniformBoundedApproximation (coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) s.y))
      ((R₀ : ℝ) / ((Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ≥0) : ℝ))
      (PrimePowerApproximation.lowDigitSum sc 6 + C1 * (Real.sqrt ((segmentDegree β r : ℝ) + 1) * o + deltaR)) := by
    intro i
    refine ScaleLemmas3.witt_filtered_mono_error (FilteredShiftedMono.filteredShifted_mono_radius (WeightedStepFiberCompatibility.filtered_shifted_of_witt_inputs (hResultApplied i)) ?_) hWeightedErrorLe
    rw [hWeightedScaleCoe, le_div_iff₀ hWeightedScalePos]
    have hCombinedProductNonneg : 0 ≤ (100 + 10 * |exponent| + 20 * C1) * Real.sqrt ((segmentDegree β r : ℝ) + 1) * (o + 1) := by positivity
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hR₀ ⊢
    rcases le_or_gt 0 X with hX | hX
    · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCOneLeSum hX) hr0
      have h2 := mul_le_mul_of_nonneg_left
        (show C1 * X * (segmentDegree β r + 1) ≤ (100 + 10 * |exponent| + 20 * C1) * X * (segmentDegree β r + 1) +
          (100 + 10 * |exponent| + 20 * C1) * Real.sqrt ((segmentDegree β r : ℝ) + 1) * (o + 1) by linarith) hWeightedScalePos.le
      linarith only [h2, hR₀]
    · have hp : 0 ≤ C1 * (segmentDegree β r + 1) * (scaledHeight2 h * shiftedLevelCount β r) := by positivity
      have h0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, h0]
  have hTransferRadiusComparison := TransferCertificate.saturated_le_of_le threePoints_injective admissiblePoint_threePoints (by norm_num) hWeightedScaleNNRealPos (R := R₀') (R' := R₀)
    (ξ := fun i => coordinateSetoid (β := β) (some (threePoints i)) Q₀ (stackScaledComap (β := β) (StructuralData.stack fun α => (weights α).toRationalApproximantFamily.toStructuralData)))
    (y := fun i => coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) s.y)) hThreeStackBounds hThreeCases2 hPointsProp
  have hTPowLeQZero : sc.T ^ exponent ≤ (Q₀ : ℝ) := by
    have h1 : sc.T ^ exponent ≤ sc.T ^ (100 + 10 * |exponent| + 20 * C1) := Real.rpow_le_rpow_of_exponent_le hOneLeT hExponentLeCombined
    have h2 : (q' : ℝ) ≤ Q x₀ := by nlinarith only [hQPrimeTPowFourLeQ x₀, hT4Ge, hqPrimePos]
    linarith [hQLeQZero3 x₀]
  have hIApplied := hI (Q := modulus) (Q' := Q₀) (R₀ := R₀') hN hBalanceI s.scaleBound2 s.depthBound s.componentBound s.joinBound
    hQZeroScaledLe hTPowLeQZero (hRadiusLeLo2.trans hLoLeLogModulus) (hLogUpper.trans hUS) hQZeroSpec (by linarith) hRZeroLower hRZeroLeGFour weights J₀
  have hL := TransferCertificate.le_of_close_left hTransferRadiusComparison hIApplied
  have hκ : hKBound6 (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) ≤ 2 * PrimePowerApproximation.lowDigitSum sc 7 := by
    have h1 := ZetaTheory.GradedFlag.ApproximationErrorBudget.kernel_bound_of_rpow_bounds hOneLeT
    have h2 : sc.T ^ (-(9 / 8) : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
      unfold PrimePowerApproximation.lowDigitSum
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    linarith
  have hu : 100 / ((Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ≥0) : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
    rw [hWeightedScaleCoe]
    refine le_trans ?_ (ScaleLemmas3.inv_t_le_low_digit_sum_seven hOneLeT)
    rw [div_le_iff₀ hWeightedScalePos, le_inv_mul_iff₀ hTPos]
    nlinarith only [hTSqLeWeightedScale, hHundredLeT, hTPos]
  have hWitness : (scaledHeight2 h * shiftedLevelCount β r)⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 7 :=
    (inv_anti₀ hTPos hTLeWeightedScale).trans (ScaleLemmas3.inv_t_le_low_digit_sum_seven hOneLeT)
  have hOneLeSqrtProduct : 1 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((segmentDegree β r : ℝ) + 1) := hsq ▸ hs1
  have key := ScaleLemmas3.scaled_sum_estimate (exponent := exponent) hOneLeSqrtProduct hDeltaNonneg (hLowDigitSumNonneg 1) (ScaleLemmas3.low_digit_sum_mono hOneLeT (by norm_num))
    (hLowDigitSumNonneg 5) (ScaleLemmas3.low_digit_sum_mono hOneLeT (by norm_num)) (hLowDigitSumNonneg 6) (ScaleLemmas3.low_digit_sum_mono hOneLeT (by norm_num)) hκ hu
    (inv_nonneg.2 hWeightedScalePos.le) hWitness (mul_nonneg hN.etaPos.le (Real.sqrt_nonneg (r * Θ)))
    (Real.sqrt_nonneg ((segmentDegree β r : ℝ) + 1)) hONonneg hDeltaRNonneg hConstantBound.le
  have hL2 := TransferCertificate.le_mono_error2 hL (le_trans (le_of_eq (by rw [← hsq]; ring)) key)
  rw [hsq] at hL2
  have hfin := PrimePowerApproximation.transfer_le hT hCardParamsLeTRoot (threePointCombination h q' R₀ (stackScaledComap (β := β) s.y)) (Q₀ := fun _ => Q₀) (Q := Q)
    (fun _ => (hLogQZeroLeLogModulus.trans hLogUpper).trans hUT) J₀ hL2 hQPrimeTPowFourLeQ hQMulTFourLe J
  refine TransferCertificate.le_mono_error2 hfin (le_of_eq ?_)
  ring

end ZetaTheory.SieveParams
