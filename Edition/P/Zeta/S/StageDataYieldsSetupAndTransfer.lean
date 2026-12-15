/- Reading edition
Converts stage data into the setup structure on the doubled index set, then uses the band
approximant hypothesis to produce the corresponding approximant with explicit parameter
bounds.
-/

module

public import P.Zeta.P.ParameterRegimeForProfileStage
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.SumTypeAndProductReindexing
public import P.Zeta.S.StageSetupAndItsConsequences
public import P.Zeta.S.StageWeightSystemAvailability
public import P.Zeta.S.StageNumericParameterAssembly
public import P.Zeta.W.WeightTransferAcrossSumIndexing
public import P.Zeta.S.StageDefectBoundBySquareRoot
public import P.Zeta.A.ApproximantWeightTwoSidedCompare
public import P.Zeta.E.EquivalenceReindexingTransport
public import P.Zeta.S.SplitIndexTranslationTransfer
public import P.Zeta.P.PositiveScaleStackEnergyBounds
public import P.Zeta.T.ThresholdLiftNormBounds
public import P.Zeta.G.GridProfileCapAndExcess
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.C.ControlledApproximationStability
import P.ZeroEstimates.P.PlaceNuDistanceEqualsCenteredDistance

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.StageAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

open Classical

theorem setup_of_stage_data {ce c : ℕ} {Θ B x : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {n m r : ℕ} {σ : Type} [Fintype σ]
    {N' eq eq₂ q₃ : ℕ} {k₀ : ℤ} {a b : σ → WeightSystem} {D R o e U δ δ₁ Condition const2 em : ℝ}
    (H : satisfiesStageHypotheses ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ Condition const2 em) :
    StageSetup ce c Θ B x sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq (splitHalfWeights a) (exponentSum6 σ eq eq₂) U := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTwoPowLe : ((2 : ℝ) ^ eq₂) ≤ 2 ^ eq :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) H.twoPowEqTwoMulLe
  have hle : eq₂ ≤ eq := by
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hc
    linarith
  refine ⟨H.scale9, H.n_eq, H.step, ⟨Sum.inl H.nonempty.some⟩, ?_, H.alphaSizeBound, H.hNLeTwoTheta, H.mLeN, ?_, ?_, ?_, H.qCondition, H.etaLeInvLogCube, H.logScaleLeN, H.hULower8⟩
  · rw [Fintype.card_sum]
    push_cast
    linarith [H.step.names]
  · rintro (α | α)
    · exact HalfThresholdStage.FifthWeights.excess_withinBounds (H.hAWithin α) _
    · exact HalfThresholdStage.FifthWeights.cap_withinBounds (H.hAWithin α) _
  · rintro (α | α)
    · exact hle
    · exact le_rfl
  · rintro (α | α)
    · exact H.scaleLeTwoPowEqTwo
    · exact H.scaleLeTwoPowEqTwo.trans hTwoPowLe

theorem exists_stage_transfer_approximant (hH : BandApproximantExists) : ∃ (threshold3 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ : ℕ) (q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → WeightSystem) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ Condition const2 em →
    SplitProfileComparisonData w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2
      em →
    Nonempty (ProfileComparisonData w sc h η (σ × Fin N') (2 ^ eq₂) q₃ (fun α => profileExcess (a α.1) (1 / 2))
      (fun α => b α.1) 0 (1 / 2)
      (N' * (D - h * (∑ α, WeightSystem.wt (cappedProfile (a α) (1 / 2)) η m 0 (topScaleIndex η)) * (eq * Real.log 2)) +
        C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N') (Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')))
      (C * e + PrimePowerApproximation.lowDigitSum sc 9) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T) (C * δ + PrimePowerApproximation.lowDigitSum sc 9)
      (δ₁ + PrimePowerApproximation.lowDigitSum sc 9) Condition (C * N' * (const2 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨c₀, hDepthSpec⟩ := SieveParams.frame_band_approximation_transfer hH
  obtain ⟨constOne, hConstOneSpec⟩ := stage_setup_consequences c₀
  obtain ⟨hJBase, hJ⟩ := stage_weight_systems_exist hH c₀
  obtain ⟨numParam, C, hCTwoLe, -, hWeightBound⟩ := exists_stage_parameter_bounds c₀ 2
  refine ⟨constOne + hJBase + numParam, C, by linarith, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := hConstOneSpec ce (by omega)
  obtain ⟨c₂, hCTwoSpec⟩ := hJ ce (by omega)
  obtain ⟨c₄, hN⟩ := hWeightBound ce (by omega)
  refine ⟨c₁ + c₂ + c₄, ?_⟩
  intro Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o ν e U δ δ₁ Condition const2 em H s
  have hParams := setup_of_stage_data H
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hh : 0 < h := lt_of_lt_of_le (by positivity) H.scale9.hPowLeH
  have hη : 0 < η := H.etaPos
  have hEtaLe : η ≤ 1 / 50 := H.etaLe.trans (by norm_num)
  have hβ : (GridBandApproximation.shiftedGrid hh hη hEtaLe 0 (topScaleIndex η)).β = h := by simp [GridBandApproximation.shiftedGrid]
  obtain ⟨hScaleOk, hMid, ⟨Ω, hGroundFamily⟩, hBalance⟩ := hR _ (by omega) Θ B x w sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq
    (splitHalfWeights a) (exponentSum6 σ eq eq₂) U hh hη hEtaLe hParams
  obtain ⟨hJNonneg, hM1, hM2, hM3, hGrowth, hLogQBound, h5, hMSix, hVariation⟩ := hCTwoSpec _ (by omega) Θ B x w sc h η n m (σ ⊕ σ)
    (Fintype.card σ) N' eq (splitHalfWeights a) (exponentSum6 σ eq eq₂) U hParams
  have hqf : modulusPair σ (2 ^ eq) (2 ^ eq₂) = fun α => 2 ^ exponentSum6 σ eq eq₂ α := funext (modulusSum_two_pow eq eq₂)
  have hFrame9 : ZetaTheory.Frame c₀ sc (GridBandApproximation.shiftedGrid hh hη hEtaLe 0 (topScaleIndex η)) (2 * Θ) (eq * Real.log 2) N'
      (pairStep3 h η a) (modulusPair σ (2 ^ eq) (2 ^ eq₂)) Ω := by
    rw [hqf]
    exact hGroundFamily
  let J : ∀ α, w.VanishingWeights sc (modulusPair σ (2 ^ eq) (2 ^ eq₂) α) (pairStep3 h η a α) := fun α =>
    Sum.rec (motive := fun α => w.VanishingWeights sc (modulusPair σ (2 ^ eq) (2 ^ eq₂) α) (pairStep3 h η a α))
      (fun β => (hJNonneg (Sum.inl β)).some) (fun β => (hJNonneg (Sum.inr β)).some) α
  let M : σ ⊕ σ → ℕ := fun α => 2 ^ (exponentSum6 σ eq eq₂ α + 2 * sc.n)
  have hCardBound : ∀ α, ((modulusPair σ (2 ^ eq) (2 ^ eq₂) α : ℕ) : ℝ) *
      ((GridBandApproximation.shiftedGrid hh hη hEtaLe 0 (topScaleIndex η)).β * sc.T) ^ c₀ ≤ M α := by
    intro α
    rw [hβ, modulusSum_two_pow]
    exact hM1 α
  have hModulusChoice : ∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * modulusPair σ (2 ^ eq) (2 ^ eq₂) α →
      Nonempty (w.VanishingWeights sc Q (pairStep3 h η a α)) := by
    intro α Q _ h1 h2
    rw [modulusSum_two_pow] at h2
    exact hM3 α Q h1 h2
  let q' : σ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have hQPrimeLower : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have hCoeffBound : ∀ i, (q' i : ℝ) * ((GridBandApproximation.shiftedGrid hh hη hEtaLe 0 (topScaleIndex η)).β * sc.T) ^ (2 * c₀) ≤
      modulusPair σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) := by
    intro i
    rw [hβ, modulusSum_two_pow]
    push_cast [q']
    exact hMSix (Sum.inr i)
  let ζ' : ∀ i, CellStableFamily w sc (q' i) (pairStep3 h η a (Sum.inr i)) := fun i => (hVariation (Sum.inr i)).choose
  have hζ' : ∀ i (X : SampleDomain → ZMod (q' i)), Uniform2 X →
      |norm2 ((ζ' i).Y X) ^ 2 - crossEnergy sc.n (pairStep3 h η a (Sum.inr i)) (pairStep3 h η a (Sum.inr i))| ≤
        1 / sc.T := fun i X hX => (hVariation (Sum.inr i)).choose_spec.norm_sq_eq_weighted_step_sum X hX
  obtain ⟨lowerFamily, upperFamily, hRootPow, hRangeAux, hApproxDist⟩ := s.controlled_approx_of_same_point
  have hν := defect_le_three_sqrt_card ce (c₁ + c₂ + c₄) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ Condition const2 em ν H s
  obtain ⟨⟨hParamOne, hParamTwo, hParamThree, hParamFour, hParamFive⟩, ⟨hRangeOne, hRayInput, hRangeThree, hRangeFour, hRangeFive, hRangeSix, hRangeSeven, hRangeEight⟩, sampleDegrees, hPeriod, hPeriodAlt, hMonoLeft, hSmall, hDenomNeZero, hSmallVal, hRatioZeroOne,
    hFinalLe, hFirstBound2, hRatioOneThreeNe, hNLast⟩ := hN _ (by omega) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ Condition const2 em H q'
    (fun _ => rfl) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T)
    (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) (e + 2 / sc.T) rfl rfl rfl rfl
  have hCombined := stack_expansion_bounds (N := N') hBalance hParamTwo hParamThree hParamFour s.rat hν hParamFive hParamOne
  have hFamilyDist := repeat_dist_le (fun α => (lowerFamily α).toStructuralData) (fun α => (upperFamily α).toStructuralData) N' hApproxDist
  have hExistsModulus : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ exponentSum6 σ eq eq₂ α : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.VanishingWeights sc Q ((splitHalfWeights a α).toBoundedStep h η)) := fun α =>
    ⟨M α, inferInstance, (hGrowth α).1, (hGrowth α).2.2.2,
      hM3 α (M α) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have hcf : ∀ k : (σ ⊕ σ) × Fin N', ControlledApprox (pairFamily3 (fun α => (lowerFamily α).toStructuralData) (fun α => (upperFamily α).toStructuralData) N' k)
      ((J k.1).toRationalApproximantFamily.toStructuralData) (2 / sc.T) := by
    rintro ⟨α | α, i⟩
    · exact (approx_two_sided_of_weights (q := 2 ^ eq₂) hScaleOk (hLogQBound (Sum.inl α)) (hExistsModulus (Sum.inl α)) (upperFamily α) (J (Sum.inl α))).1
    · exact (approx_two_sided_of_weights (q := 2 ^ eq) hScaleOk (hLogQBound (Sum.inr α)) (hExistsModulus (Sum.inr α)) (lowerFamily α) (J (Sum.inr α))).1
  have hStackIndep := ControlledApprox.stack hcf
  have hy₀ : ∀ X : SampleDomain → ∀ k : (σ ⊕ σ) × Fin N', ZMod (modulusPair σ (2 ^ eq) (2 ^ eq₂) k.1), Uniform2 X →
      w.PathApproximation ((replicateFamily N' s.y).Y X) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) *
        Real.log sc.T) (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) ∧
      dist ((replicateFamily N' s.y).Y X) (w.stackedOutput N' J fun k ω => X ω k) ≤
        (e + 2 / sc.T) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) := fun X hX =>
    ⟨hCombined X hX, le_trans (dist_triangle _ _ _) (le_trans (add_le_add (hFamilyDist X hX) (hStackIndep X hX)) hSmall)⟩
  have hI : AdaptedPathDistanceIdentity w.A := fun ℓ x x' hx hx' => dist_nu_eq_dist_centered w.exact ℓ hx hx'
  obtain ⟨sizeCeiling, hNatCast, y', -, hnr, hrNeTop, hMulLe, hkp, hMapEq⟩ := hDepthSpec w hI sc (GridBandApproximation.shiftedGrid hh hη hEtaLe 0 (topScaleIndex η))
    (2 * Θ) (eq * Real.log 2) hMid σ σ N' (pairStep3 h η a) (modulusPair σ (2 ^ eq) (2 ^ eq₂)) Ω hFrame9 J M hCardBound hM2 hModulusChoice q'
    hQPrimeLower hCoeffBound ζ' hζ' (replicateFamily N' s.y) _ _ _ (e + 2 / sc.T) hy₀ hRangeOne hRayInput hRangeThree (by rw [hβ]; exact hRangeFour) hRangeFive hRangeSix hRangeSeven hRangeEight
    ((h * sc.T) ^ 2) sc.T (1 / sc.T) hBalance sampleDegrees (by rw [hβ]; exact hPeriod) (by rw [hβ]; exact hPeriodAlt)
  have hDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := Real.rpow_nonneg (by linarith) _
  have hmn : m ≤ sc.n := by
    have := H.mLeN
    rw [← H.n_eq] at this
    exact_mod_cast this
  have hHalfAll : ∀ k : σ × Fin N', (profileExcess (a k.1) (1 / 2)).withinBounds m 0 (topScaleIndex η) := fun k =>
    HalfThresholdStage.FifthWeights.excess_withinBounds (H.hAWithin k.1) _
  have hCompatible : ∀ k : σ × Fin N', ControlledApprox ((J (Sum.inl k.1)).toRationalApproximantFamily.toStructuralData) ((upperFamily k.1).toStructuralData) (2 / sc.T) := fun k =>
    (approx_two_sided_of_weights (q := 2 ^ eq₂) hScaleOk (hLogQBound (Sum.inl k.1)) (hExistsModulus (Sum.inl k.1)) (upperFamily k.1) (J (Sum.inl k.1))).2
  have hStackLift : ControlledApprox y' (StructuralData.stack fun k : σ × Fin N' => (upperFamily k.1).toStructuralData)
      ((e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) +
        Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2)) := fun X hX =>
    le_trans (dist_triangle _ _ _) (add_le_add (hnr X hX) (ControlledApprox.stack hCompatible X hX))
  have hApprox : PrimePowerApproximation.UniformStackApproximation sc (fun k : (σ ⊕ σ) × Fin N' => pairStep3 h η a k.1) (replicateFamily N' s.y)
      (3 * sc.n * Real.log sc.Y) U δ := by
    rw [pairStep_eq_elim]
    exact stack_dominates_valuation N' s.abv
  refine ⟨⟨y', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hβ] at hrNeTop
    exact pathApprox_mono hrNeTop hSmallVal hDenomNeZero hRatioZeroOne
  · by_cases hx : ∃ X : SampleDomain → (Box fun _ : σ × Fin N' => 2 ^ eq₂), Uniform2 X
    · obtain ⟨X, hX⟩ := hx
      refine (le_of_eq (unselectedFactor_eq_normFromZero y' X hX)).trans ?_
      have e1 := ThresholdLiftNorms.norm_from_zero_le_dist_add (y'.Y X) ((StructuralData.stack fun k : σ × Fin N' => (upperFamily k.1).toStructuralData).Y X)
      have e2 : norm2 ((StructuralData.stack fun k : σ × Fin N' => (upperFamily k.1).toStructuralData).Y X) ^ 2 ≤
          (m + 1) * Fintype.card (σ × Fin N') :=
        PositiveScaleEnergy.positive_scale_stack_norm_sq_le (q := 2 ^ eq₂) (a := fun k : σ × Fin N' => profileExcess (a k.1) (1 / 2))
          hOneLeT hh hη hEtaLe hmn hHalfAll (fun k => upperFamily k.1) (fun k => hRangeAux k.1) X hX
      have hNormBound : norm2 ((StructuralData.stack fun k : σ × Fin N' => (upperFamily k.1).toStructuralData).Y X) ≤
          Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := (le_abs_self _).trans (Real.abs_le_sqrt e2)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hSqrtLe : Real.sqrt (Fintype.card (σ × Fin N')) ≤ Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
      have hSqrtNonneg := Real.sqrt_nonneg ((m + 1) * Fintype.card (σ × Fin N'))
      have hNormChain := (hStackLift X hX).trans hFirstBound2
      calc norm2 (y'.Y X) ≤ _ := e1
        _ ≤ Real.sqrt (Fintype.card (σ × Fin N')) + Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
          add_le_add hNormChain hNormBound
        _ ≤ C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := by
          have h7 := mul_le_mul_of_nonneg_right hCTwoLe hSqrtNonneg
          linarith
    · unfold familyNorm
      rw [dif_neg hx]
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  · exact ⟨fun k => upperFamily k.1, fun k => hRangeAux k.1, fun X hX => (hStackLift X hX).trans hFinalLe⟩
  · intro Q _ hQ hQl MaskPayloadIndex
    have hU' : U - eq * Real.log 2 - ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T ≤ U := by
      have u1 : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
      have hLogTermNonneg : 0 ≤ ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hOneLeT)
      linarith only [u1, hLogTermNonneg]
    have hk := le_stack_of_dominates_valuation (replicateFamily N' s.y) hApprox (Q₀ := fun _ : σ => 2 ^ (eq + 2 * sc.n))
      (fun j => (hGrowth (Sum.inr j)).1)
      (fun j => ⟨(hGrowth (Sum.inr j)).2.1, (hGrowth (Sum.inr j)).2.2.1.trans (by
        have hLogNonneg := Real.log_nonneg hOneLeT
        linarith only [hLogNonneg])⟩)
      (fun j => (hM3 (Sum.inr j) (2 ^ (eq + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some)
      (Q := Q) hQ (fun k => ⟨(hQl k).1, (hQl k).2.trans hU'⟩) MaskPayloadIndex
    refine le_mono_error2 (hkp _ _ hk) ?_
    have hCardSum : (Fintype.card ((σ ⊕ σ) × Fin N') : ℝ) = 2 * Fintype.card (σ × Fin N') := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    have hSqrtTwoLe : Real.sqrt 2 ≤ 2 := by
      have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have h2 := Real.sqrt_nonneg 2
      nlinarith only [h1, h2]
    have hδ := H.firstNonneg
    have hDeltaSqrtTwo : δ * Real.sqrt 2 ≤ C * δ + PrimePowerApproximation.lowDigitSum sc 9 := by
      have hMulLeft := mul_le_mul_of_nonneg_left hSqrtTwoLe hδ
      have hMulRight := mul_le_mul_of_nonneg_right hCTwoLe hδ
      linarith only [hMulLeft, hMulRight, hDigitSumNonneg]
    rw [hCardSum, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc δ * (Real.sqrt 2 * Real.sqrt (Fintype.card (σ × Fin N'))) =
        (δ * Real.sqrt 2) * Real.sqrt (Fintype.card (σ × Fin N')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hDeltaSqrtTwo (Real.sqrt_nonneg _)
  · intro ζ₁ hζ₁
    have h1 := stack_le_after_shift s.upper N' ζ₁ hζ₁
    have h2 := hMapEq (StructuralData.smul (1 / 2) (StructuralData.stack fun k => (ζ₁ k).toStructuralData)) (boxIntegerLift σ q₃ N') _ h1
    have hact : (shiftResidues (boxIntegerLift σ q₃ N') : (∀ k : σ × Fin N', ZMod (modulusPair σ (2 ^ eq) (2 ^ eq₂) (Sum.inl k.1))) →
        (Box fun _ : σ × Fin N' => q₃) → _) = liftAdd := by
      funext X d k
      simp [shiftResidues, liftAdd, boxIntegerLift]
    rw [hact] at h2
    refine le_mono_error2 (EquivalenceReindexing.le_congr_right_of_nondegenerate (fun X hX => ?_) h2) ?_
    · show _ = (0 : ℝ≥0) • partitionValue w.A.toEquivariantModel X ⊞₂ _
      rw [MetricCone.zero_smul', AuxiliaryTheory.MetricCone.zero_box]
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDigitSumNonneg) (Real.sqrt_nonneg _)
  · exact asympMonotone_mono (hMulLe Condition (N' * const2) (N' * em) (stack_asympMonotone N' s.mod) hMonoLeft) hRatioOneThreeNe hNLast

end ZetaTheory.DefectVanishesOn.StageAssembly
