/- Reading edition
States that constants exist so that, under the parameter and scale conditions and the
step family bounds, for most good primes with density at least one eighth, the distance
between a scaled fibre interpolation of the scaled step families at the point (0,1) and
the node frame sum of the lifted step families is at most the stated bound. The name
gradedMatrixAction states a graded matrix action. The statement is this distance
estimate.
-/

module
public import P.Zeta.L.LiftedStepFamilyWeights
public import P.Zeta.P.ProjectiveNodeInterpolation
import P.Zeta.F.FibreInterpolationBoxSumBound
import P.Zeta.T.ThreePointNodeSectionAndInterp
import P.Zeta.C.ConeSumAndProfileStability
import P.Zeta.P.PrimeAdmissibilityBounds
import P.Zeta.S.StepFamilyPrimeWeightData
import P.Zeta.S.ScaledGammaProfileIdentity
import P.Zeta.R.RampTableApproximation
import P.Zeta.S.ScalarActionLipschitzBound
import P.Zeta.R.RampTableProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.StableLeadForGoodPrimes

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

open Classical in
theorem gradedMatrixAction : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {stepFamily : Φ × Fin (r + 1) → WeightSystem},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    (∀ α j k, (stepFamily α j k : ℝ) ≤ r * ((stepFamily α j k : ℝ) - stepFamily α (j + 1) k)) →
    (∀ α j k, stepFamily α j k ≤ DefectVanishesOn.extendedProfile3 r η k₀ α.2 j k) → (∀ α j k, ¬ DefectVanishesOn.insideCentralWindow η k → stepFamily α j k = 0) →
    sc.ω.ForMostGoodPrimes (1 / 8) fun P => ∀ E : SampleDomain → GridParameters Φ β r → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
      dist (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r))⁻¹ •
        fibreInterp (P : ℕ) (Finset.univ.image fun i : Fin 3 => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints i)))
          (GradedFlag.nodeInterpValues P sc.n threePoints (fun i => some (threePoints i)) (Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r))
            (fun _ => (shiftedLevelCount β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => StepFamilyLift.scaledStepFamily2 h η β r stepFamily) E)
          (GradedFlag.projectivePoint2 (P : ℕ) (0, 1)) : (w.core P).W'.M.F))
        ((1 : ℝ≥0) • GradedFlag.nodeFrameSum P sc.n (fun φ l => (liftedStepFamily (β := β) h η stepFamily (φ, l)).toBoundedStep h η) E (some 0)) ≤
      (C * PrimePowerApproximation.lowDigitSum sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
  obtain ⟨c₄, h₄⟩ := RampTable.exists_prime_admissibility_bounds
  obtain ⟨c₁, h₁⟩ := RampTable.exists_step_family_weight_datum
  obtain ⟨c₆, h₆⟩ := RampTable.exists_rampTable_properties
  refine ⟨max c₄ (max c₁ c₆), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc stepFamily hN hScaleConditionsHyp hst hle hoff
  have hMonoMax := hScaleConditionsHyp.mono (le_max_left c₄ (max c₁ c₆))
  have hR₁ := hScaleConditionsHyp.mono ((le_max_left c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  have hRForSix := hScaleConditionsHyp.mono ((le_max_right c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  obtain ⟨hScaleSpec, hScaleAux, hScaleBound⟩ := h₆ hN hRForSix hst hle hoff
  refine PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω) (PrimeWeights2.for_most_good_primes_of_forall_mem (ω := sc.ω) fun P hP => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have hSevenLeP : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  obtain ⟨hrAux, -, -, -, -, hnLog, hSumLe⟩ := h₄ hN hMonoMax P hP
  obtain ⟨hcard, hCardAux, ℓ, hEllSpec3, hℓ⟩ := RampTable.exists_three_point_node_section P hSevenLeP
  choose L hGeneratedDatum hLUpper hLc hMuSpec using h₁ hN hR₁ hst hle hoff P hP
  have hr : 1 ≤ r := hN.one_le_r
  have hη : 0 < η := hN.etaPos
  have hh : 0 < h := hN.h_pos
  have hScaleNonneg : 0 ≤ scaledHeight2 h := by unfold scaledHeight2; positivity
  have hAEqScale : ∀ α, (L α).a = Real.toNNReal (scaledHeight2 h) := fun α => by rw [← hGeneratedDatum α, Real.toNNReal_coe]
  have hX : fibreInterp (P : ℕ) (Finset.univ.image fun i : Fin 3 => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints i)))
        (GradedFlag.nodeInterpValues P sc.n threePoints (fun i => some (threePoints i)) (Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r))
          (fun _ => (shiftedLevelCount β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => StepFamilyLift.scaledStepFamily2 h η β r stepFamily) E)
        (GradedFlag.projectivePoint2 (P : ℕ) (0, 1)) =
      fibreInterp (P : ℕ) (Finset.univ.image fun i : Fin 3 => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints i)))
        (fun v => coneSum Finset.univ fun b => nodeShellPoint (w.sys P hSevenLeP) sc.n ((L b).a • GridApproximation.linearStageWeights (segmentDegree β r) (L b).b (L b).c)
          (fun o l => E o (b, l)) (ℓ v)) (IntegralProjectivePoint.weightLevelSet (P : ℕ) (some 0)) := by
    rw [RampTable.fibre_interp_three_points_section P hSevenLeP _ _ _ _ hScaleSpec hE ℓ hℓ, hCardAux]
    simp only [RampTable.smul_gamma_profile_eq_linear_step hr, hAEqScale, hLUpper, hLc]
  have hSystemEstimate := RampTable.dist_fibre_interp_box_sum_le (w.sys P hSevenLeP) w.uniform_zilber_pink_of_reduction sc.one_le_n hSevenLeP hrAux L hcard ℓ hEllSpec3
    (fun b j μ hμ => hMuSpec b j μ hμ) hE (some 0)
  rw [← hX] at hSystemEstimate
  simp only [hAEqScale, hLUpper, hLc, Real.coe_toNNReal _ hScaleNonneg] at hSystemEstimate
  have hK : (coneSum Finset.univ fun b => nodeShellPoint (w.sys P hSevenLeP) sc.n
        (LayerDecomposition.highWeightTable (segmentDegree β r) (scaledHeight2 h) ((stepFamily b).toBoundedStep h η) (WeightSystem.toBoundedStep (fun j k => (r : ℝ≥0) * stepFamily b j k) h η))
        (fun o l => E o (b, l)) (some 0)) =
      GradedFlag.nodeFrameSum (w := w) P sc.n (fun b => LayerDecomposition.highWeightTable (segmentDegree β r) (scaledHeight2 h) ((stepFamily b).toBoundedStep h η)
        (WeightSystem.toBoundedStep (fun j k => (r : ℝ≥0) * stepFamily b j k) h η)) E (some 0) := by
    unfold GradedFlag.nodeFrameSum
    rw [dif_pos hSevenLeP]
  rw [hK] at hSystemEstimate
  have hFamilyEstimate := RampTable.dist_smul_eval_le_of_close (w := w) P _ (fun φ l => (liftedStepFamily (β := β) h η stepFamily (φ, l)).toBoundedStep h η)
    hScaleAux hScaleBound ((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r))⁻¹) (by positivity : (0 : ℝ) ≤ 10 * η)
    (fun φ l j μ => RampTable.rampTable_approx_error_le hN hle hoff φ l j μ) hE
  rw [one_smul]
  refine (dist_triangle _ (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r))⁻¹) •
    GradedFlag.nodeFrameSum (w := w) P sc.n (fun b => LayerDecomposition.highWeightTable (segmentDegree β r) (scaledHeight2 h) ((stepFamily b).toBoundedStep h η)
      (WeightSystem.toBoundedStep (fun j k => (r : ℝ≥0) * stepFamily b j k) h η)) E (some 0)) _).trans ?_
  refine (add_le_add ((RampTable.dist_smul_le_mul_dist P _ _ _).trans
    (mul_le_mul_of_nonneg_left hSystemEstimate (by positivity))) hFamilyEstimate).trans ?_
  have hOneLeShiftedLevelCountCast : (1 : ℝ) ≤ shiftedLevelCount β r := by
    have : 1 ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; omega
    exact_mod_cast this
  have hA : (0 : ℝ) < 3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) := by unfold scaledHeight2; positivity
  have hScaledInvCastEq : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  rw [hScaledInvCastEq]
  have hWideParamCard : Fintype.card (GridParameters Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (segmentDegree β r + 1) := by
    simp [GridParameters, Fintype.card_prod]
  have hProductCardLeWide : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (GridParameters Φ β r) : ℝ) := by
    rw [hWideParamCard]
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hWideCardNonneg : (0 : ℝ) ≤ (Fintype.card (GridParameters Φ β r) : ℝ) := Nat.cast_nonneg _
  have hWideCardLe : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ ((Fintype.card (GridParameters Φ β r) : ℝ) + 1) *
      Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (GridParameters Φ β r)) with h0 | hpos
    · rw [h0]; simp
    · have h1 : (1 : ℝ) ≤ (Fintype.card (GridParameters Φ β r) : ℝ) := by exact_mod_cast hpos
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_one] at h2
      nlinarith
  have hs0 : 0 ≤ Real.sqrt (LayerDecomposition.logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n) := Real.sqrt_nonneg _
  have hSqrtWideCardNonneg : 0 ≤ Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) := Real.sqrt_nonneg _
  have hProductCardMulSqrtLe : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (LayerDecomposition.logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n) ≤
      ((Fintype.card (GridParameters Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (GridParameters Φ β r)) *
        Real.sqrt (LayerDecomposition.logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n) :=
    mul_le_mul_of_nonneg_right (hProductCardLeWide.trans hWideCardLe) hs0
  have hWideCardSqrtBound : ((Fintype.card (GridParameters Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (GridParameters Φ β r)) *
        Real.sqrt (LayerDecomposition.logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n) ≤
      Real.sqrt (Fintype.card (GridParameters Φ β r)) * (PrimePowerApproximation.lowDigitSum sc 1 * (3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ))) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hSumLe hSqrtWideCardNonneg]
  have hScaledSqrtBound : (3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ))⁻¹ *
      ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (LayerDecomposition.logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n)) ≤
      PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)) / 2 := by
    rw [inv_mul_le_iff₀ hA]
    nlinarith [hProductCardMulSqrtLe, hWideCardSqrtBound]
  have hLowDigitSumLe : PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.hundred_le_T]) (by norm_num)
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg (by linarith [sc.hundred_le_T]) _
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (le_trans (by norm_num) hSevenLeP)
  have hx0 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hnLogPLeRTheta : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ r * Θ := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (GridParameters Φ β r) : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ))) ≤
      Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (GridParameters Φ β r) : ℝ) := by
    rw [Real.sqrt_mul hWideCardNonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnLogPLeRTheta) hSqrtWideCardNonneg
  have hTenEtaMulSqrtLe := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 10 * η)
  have hLowDigitSumMulSqrtWideCardLe := mul_le_mul_of_nonneg_right hLowDigitSumLe hSqrtWideCardNonneg
  nlinarith [hScaledSqrtBound, hTenEtaMulSqrtLe, hLowDigitSumMulSqrtWideCardLe, hSqrtWideCardNonneg, hLowDigitSumNonneg]

end ZetaTheory.SieveParams.StableLeadForGoodPrimes
