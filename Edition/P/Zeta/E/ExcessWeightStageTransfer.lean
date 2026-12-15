/- Reading edition
Transfers a shared interval expansion to excess weights by cutting out a threshold and
bounds the resulting valuation error on a shorter interval.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.C.CutoutApproximationForExcessProfiles
public import P.Zeta.V.ValuationDominationOperations
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.C.CutOutCompatibilityLemmas
public import P.Zeta.T.TruncationAndLogLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.TruncationLemmas2

theorem three_low_digit_four_le_five {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) : 3 * PrimePowerApproximation.lowDigitSum sc 4 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  set x := sc.T ^ ((2 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx3 : 3 ≤ x := by
    have hx2 : x ^ (243 : ℕ) = sc.T ^ (2 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]; norm_num
    by_contra hAuxBound15
    have hlt : x < 3 := lt_of_not_ge hAuxBound15
    have h1 : x ^ (243 : ℕ) < 3 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (2 : ℕ) := le_self_pow₀ hOneLeT5 (by norm_num)
    have h3 : (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h5 : sc.T ^ (2 : ℕ) < sc.T ^ (2 : ℕ) :=
      calc sc.T ^ (2 : ℕ) = x ^ (243 : ℕ) := hx2.symm
        _ < 3 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := hT.1
        _ ≤ sc.T ^ (2 : ℕ) := h2
    exact lt_irrefl _ h5
  have hLowDigitSumFiveEq : PrimePowerApproximation.lowDigitSum sc 5 = x * PrimePowerApproximation.lowDigitSum sc 4 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [hx, ← Real.rpow_add hTPos4]
    norm_num
  have h4 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 4 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  rw [hLowDigitSumFiveEq]
  nlinarith

theorem move_excess_weights : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ deltaR : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    θ ≤ 1 → (∀ α, q' α ∣ q α ∧ (q' α : ℝ) * sc.T ^ c ≤ q α ∧ zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ → 0 ≤ zc →
    ∀ s : HasLocalProductExpansion w sc h η P q D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η (excessWeights θ P) q (D + S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * deltaR) (ε + o₁ sc),
        s'.y = cutOutInWeight θ s.y ∧ ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (excessWeights θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cc, hcc⟩ := PrimePowerApproximation.controlled_approx_cutout_excess
  obtain ⟨auxConst, hca⟩ := PrimePowerApproximation.dominates_valuation_excess
  refine ⟨max cc auxConst, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ deltaR θ q' _ hT _ hsup hWithinBounds hQAux hqz hCoordHeightBound hMz
    hBalance6 hRS hScaleLe17 hDataEq hLogQBound8 hLogSumLeU hIndexLower3 hU hθ hq' hM1 hXAux13 s
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hTwoLeT : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have hLogTwoLeLogT : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hTwoLeT
  have hOneLeTPow : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ hOneLeT5
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hOneLeCardSigma : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have hCcLeMax : ((cc : ℕ) : ℝ) ≤ ((max cc auxConst : ℕ) : ℝ) := by exact_mod_cast le_max_left cc auxConst
  have hAuxConstLeMax : ((auxConst : ℕ) : ℝ) ≤ ((max cc auxConst : ℕ) : ℝ) := by exact_mod_cast le_max_right cc auxConst
  have eL : (((max cc auxConst : ℕ) : ℝ) + 30) * Real.log sc.T = ((max cc auxConst : ℕ) : ℝ) * Real.log sc.T + 30 * Real.log sc.T := by ring
  have hMaxMulLogTNonneg : 0 ≤ ((max cc auxConst : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogTNonneg
  have hLoAddLe : lo + 30 * Real.log sc.T ≤ U := by linarith
  have hLoShiftLe : lo + ((auxConst : ℕ) + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (add_le_add_right hAuxConstLeMax 30) hLogTNonneg
    linarith
  have hAuxLogBound : ((auxConst : ℝ) + 30) * Real.log sc.T ≤ U := by linarith
  have hQRatio : ∀ α, (q' α : ℝ) * sc.T ^ cc ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (le_max_left cc auxConst)) (Nat.cast_nonneg _)) (hq' α).2.1
  have hCardSigmaLeTRoot : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by linarith) hCoordHeightBound) hMz
  have hlq : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogQBound8 α]
  have hQPrimeLeQ : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (hOneLeTPow cc)) (hQRatio α)
  have hLogQPrimeBound : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q' α)) (hQPrimeLeQ α)).trans (hlq α)
  have hShiftValid : ∀ α, (excessWeights θ P α).withinBounds m k₀ k₁ := excess_weights_within_bounds θ hWithinBounds
  have hMinWithinBounds : ∀ α, (cappedWeights θ P α).withinBounds m k₀ k₁ := fun α => withinBounds_min_const θ (hWithinBounds α)
  have hAverageWithinBounds : ∀ α, WeightSystem.withinBounds (fun j k => (1 / 2 : ℝ≥0) * (P α j k + min (P α j k) θ)) m k₀ k₁ :=
    fun α => withinBounds_half_add_min θ (hWithinBounds α)
  have hSubBoundedStep : ∀ α, (excessWeights θ P α).toBoundedStep h η = fun j μ => (P α).toBoundedStep h η j μ - θ := fun α =>
    toBoundedStep_sub_const (P α) h η θ
  have hMinBoundedStep : ∀ α, (cappedWeights θ P α).toBoundedStep h η = fun j μ => min ((P α).toBoundedStep h η j μ) θ := fun α =>
    toBoundedStep_min_const (P α) h η θ
  have hStepAux := fun α => toBoundedStep_half_add_min (P α) h η θ
  have hExistsZeta : ∀ α, ∃ ζ : CellStableFamily w sc (q α) ((excessWeights θ P α).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ := fun α =>
    (hsup _ (hShiftValid α)).2 (q α) (hQAux α) (hlq α)
  choose liftFamily hGood3 using hExistsZeta
  have hCoordControlledApprox : ∀ α, ControlledApprox (cutOutInWeight θ (s.ζ α).toStructuralData) (liftFamily α).toStructuralData (PrimePowerApproximation.lowDigitSum sc 4) := by
    intro α
    have hOneLeQ : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
    have hx1 : (1 : ℝ) ≤ (q α : ℝ) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le hOneLeQ (hOneLeTPow 10)
    obtain ⟨Q, hQPos, hQx, hLogQ, hLogQUpper⟩ := exists_nat_ge_with_log_bounds (lo := lo) hx1
    have : NeZero Q := ⟨hQPos.ne'⟩
    have hQCastPos : (0 : ℝ) < Q := by exact_mod_cast hQPos
    have hx2 : (1 : ℝ) ≤ (Q : ℝ) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hQPos) (hOneLeTPow 10)
    obtain ⟨Q₂, hQTwoPos, hQ2Spec, hLogQTwo, hLogQTwoUpper⟩ := exists_nat_ge_with_log_bounds (lo := lo) hx2
    have : NeZero Q₂ := ⟨hQTwoPos.ne'⟩
    have hLogQT : Real.log ((q α : ℝ) * sc.T ^ 10) = Real.log (q α) + 10 * Real.log sc.T := by
      rw [Real.log_mul (hpos (q α)).ne' (pow_pos hTPos4 10).ne', Real.log_pow]; push_cast; ring
    have hLogQMulT10 : Real.log ((Q : ℝ) * sc.T ^ 10) = Real.log Q + 10 * Real.log sc.T := by
      rw [Real.log_mul hQCastPos.ne' (pow_pos hTPos4 10).ne', Real.log_pow]; push_cast; ring
    rw [hLogQT] at hLogQUpper
    rw [hLogQMulT10] at hLogQTwoUpper
    have hLogQLe4 : Real.log Q ≤ U - 19 * Real.log sc.T := by
      have hm : max (Real.log (q α) + 10 * Real.log sc.T) lo ≤ U - 20 * Real.log sc.T :=
        max_le (by linarith [hLogQBound8 α]) (by linarith)
      linarith
    have hLogQLeUAdd : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have hLogQ2Le : Real.log Q₂ ≤ U + 30 * Real.log sc.T := by
      have hm : max (Real.log Q + 10 * Real.log sc.T) lo ≤ U + 20 * Real.log sc.T :=
        max_le (by linarith) (by linarith)
      linarith
    have hLogQLeTPow : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := hLogQLeUAdd.trans hU
    have hLogQTwoLeTPow : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := hLogQ2Le.trans hU
    have fa : Nonempty (w.VanishingWeights sc Q ((P α).toBoundedStep h η)) := (hsup _ (hWithinBounds α)).1 Q hLogQ hLogQLeUAdd
    have hMinWeightsExist : Nonempty (w.VanishingWeights sc Q fun j μ => min ((P α).toBoundedStep h η j μ) θ) := by
      rw [← hMinBoundedStep α]; exact (hsup _ (hMinWithinBounds α)).1 Q hLogQ hLogQLeUAdd
    have fr : Nonempty (w.VanishingWeights sc Q fun j μ => (P α).toBoundedStep h η j μ - θ) := by
      rw [← hSubBoundedStep α]; exact (hsup _ (hShiftValid α)).1 Q hLogQ hLogQLeUAdd
    have core_conclusion_of_finiteness_inputs : Nonempty (w.VanishingWeights sc Q₂ ((P α).toBoundedStep h η)) := (hsup _ (hWithinBounds α)).1 Q₂ hLogQTwo hLogQ2Le
    have exists_sections_realizing_homogeneous : Nonempty (w.VanishingWeights sc Q₂ fun j μ => min ((P α).toBoundedStep h η j μ) θ) := by
      rw [← hMinBoundedStep α]; exact (hsup _ (hMinWithinBounds α)).1 Q₂ hLogQTwo hLogQ2Le
    have hAverageWeightsExist : Nonempty (w.VanishingWeights sc Q
        ((1 / 2 : ℝ≥0) • ((P α).toBoundedStep h η + fun j μ => min ((P α).toBoundedStep h η j μ) θ))) := by
      rw [← hStepAux α]; exact (hsup _ (hAverageWithinBounds α)).1 Q hLogQ hLogQLeUAdd
    have ch : ∃ averagedWeights : CellStableFamily w sc (q α)
        ((1 / 2 : ℝ≥0) • ((P α).toBoundedStep h η + fun j μ => min ((P α).toBoundedStep h η j μ) θ)), PrimePowerApproximation.CellApproximationBounds averagedWeights := by
      rw [← hStepAux α]; exact (hsup _ (hAverageWithinBounds α)).2 (q α) (hQAux α) (hlq α)
    have hMinFamilyPrimeExists : ∃ ζ' : CellStableFamily w sc (q' α) (fun j μ => min ((P α).toBoundedStep h η j μ) θ), PrimePowerApproximation.CellApproximationBounds ζ' := by
      rw [← hMinBoundedStep α]; exact (hsup _ (hMinWithinBounds α)).2 (q' α) (hq' α).2.2 (hLogQPrimeBound α)
    obtain ⟨minFamily, hMinFamilySpec⟩ : ∃ minFamily : CellStableFamily w sc (q α) (fun j μ => min ((P α).toBoundedStep h η j μ) θ), PrimePowerApproximation.CellApproximationBounds minFamily := by
      rw [← hMinBoundedStep α]; exact (hsup _ (hMinWithinBounds α)).2 (q α) (hQAux α) (hlq α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => (P α).toBoundedStep h η j μ - θ) = b →
        ∀ upperFamily : CellStableFamily w sc (q α) b, PrimePowerApproximation.CellApproximationBounds upperFamily →
          ControlledApprox (cutOutInWeight θ (s.ζ α).toStructuralData) upperFamily.toStructuralData (PrimePowerApproximation.lowDigitSum sc 4) := by
      intro b hb upperFamily hBAux
      subst hb
      exact hcc (w := w) (sc := sc) (q := q α) (q' := q' α) (Q := Q) (a := (P α).toBoundedStep h η) (θ := θ)
        hT hθ (hq' α).1 (hQRatio α) hQx hLogQLeTPow fa hMinWeightsExist fr hMinFamilyPrimeExists (Q₂ := Q₂) hQ2Spec hLogQTwoLeTPow core_conclusion_of_finiteness_inputs exists_sections_realizing_homogeneous hAverageWeightsExist ch
        (s.good α) hMinFamilySpec hBAux
    exact key _ (hSubBoundedStep α).symm (liftFamily α) (hGood3 α)
  have hLowDigitSumFourPos : 0 < PrimePowerApproximation.lowDigitSum sc 4 := by
    unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_pos_of_pos hTPos4 _
  have hSqrtSumSqEq : Real.sqrt (∑ _α : σ, PrimePowerApproximation.lowDigitSum sc 4 ^ 2) = PrimePowerApproximation.lowDigitSum sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq hLowDigitSumFourPos.le, mul_comm]
  have hLowDigitSumLeError : PrimePowerApproximation.lowDigitSum sc 4 ≤ o₁ sc := by
    show PrimePowerApproximation.lowDigitSum sc 4 ≤ PrimePowerApproximation.lowDigitSum sc 5
    exact low_digit_sum_mono2 hOneLeT5 (by norm_num)
  have hTripleLowDigitSumLeError : 3 * PrimePowerApproximation.lowDigitSum sc 4 ≤ o₁ sc := three_low_digit_four_le_five hT
  have hFamilyControlledApprox : ControlledApprox (cutOutInWeight θ s.y) (StructuralData.stack fun α => (liftFamily α).toStructuralData)
      ((ε + o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    intro X hX
    have h1 := ControlledApprox.cutOutInWeight θ s.controlled_approx_of_same_point X hX
    have h2 : dist ((cutOutInWeight θ (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X) ((StructuralData.stack fun α => (liftFamily α).toStructuralData).Y X) ≤
        PrimePowerApproximation.lowDigitSum sc 4 * Real.sqrt (Fintype.card σ) := by
      rw [zeroSet_stack_comm θ (fun α => (s.ζ α).toStructuralData) X hX, ← hSqrtSumSqEq]
      exact (ControlledApprox.stack (e := fun _ => PrimePowerApproximation.lowDigitSum sc 4) fun α => hCoordControlledApprox α) X hX
    have h3 := dist_triangle ((cutOutInWeight θ s.y).Y X) ((cutOutInWeight θ (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X)
      ((StructuralData.stack fun α => (liftFamily α).toStructuralData).Y X)
    have h4 : PrimePowerApproximation.lowDigitSum sc 4 * Real.sqrt (Fintype.card σ) ≤ o₁ sc * Real.sqrt (Fintype.card σ) :=
      mul_le_mul_of_nonneg_right hLowDigitSumLeError (Real.sqrt_nonneg _)
    have e : (ε + o₁ sc) * Real.sqrt (Fintype.card σ) =
        ε * Real.sqrt (Fintype.card σ) + o₁ sc * Real.sqrt (Fintype.card σ) := by ring
    rw [e]
    linarith
  have hOneLeCardZ : 1 ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le hOneLeCardSigma hCoordHeightBound
  have hOneLeSqrtCardMulZ : 1 ≤ Real.sqrt (Fintype.card σ * z) := Real.one_le_sqrt.mpr hOneLeCardZ
  have hSqrtCardMulZSq : Real.sqrt (Fintype.card σ * z) ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
  have hSqrtLeS1 : Real.sqrt (Fintype.card σ * z) ≤ S₁ := by nlinarith
  have hH : Real.log (Fintype.card (Box q)) ≤ Real.sqrt (Fintype.card σ * z) ^ 2 := by
    rw [hSqrtCardMulZSq]; exact log_card_box_le hqz
  have hS₁ := hBalance6.hBase3
  have hDeltaRPos : 0 < deltaR := lt_of_lt_of_le (by positivity) hBalance6.lo_le2
  have hThetaLeOne : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hDeltaRAux := entropy_term_le_hundred_log hS₁ hBalance6.lo_le2 hBalance6.hInvLeOne hOneLeSqrtCardMulZ hSqrtLeS1 hThetaLeOne
  have hScaleBound := hundred_mul_log_le_half hS₁ (by linarith) (le_of_eq_of_le hSqrtCardMulZSq hScaleLe17)
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * Real.sqrt (Fintype.card σ * z) * (1 + Real.log (Real.sqrt (Fintype.card σ * z) / deltaR)) + 1
      ≤ S₁ := by linarith
  have hD : D ≤ S / 10 ^ 9 := by linarith [hBalance6.hHundredLe7]
  have hRatAux := pathApprox_smoothing hBalance6 θ (hThetaLeOne.trans (by linarith)) hOneLeSqrtCardMulZ hSqrtLeS1 hH hR hR' hD s.rat
  have hShiftedYSpec : HasUniformPathApproximation (cutOutInWeight θ s.y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S) (o + 5 * deltaR) :=
    pathApprox_mono hRatAux (by linarith) le_rfl (by nlinarith)
  have hAllQPrime : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q' α) (boundedStepFamily h η P α)) ∧
        Nonempty (w.VanishingWeights sc (Q' α) (fun m μ => min (boundedStepFamily h η P α m μ) θ)) ∧
        Nonempty (w.VanishingWeights sc (Q' α) (fun m μ => boundedStepFamily h η P α m μ - θ)) ∧
        Nonempty (w.VanishingWeights sc (Q' α) ((1 / 2 : ℝ≥0) • (boundedStepFamily h η P α + fun m μ => min (boundedStepFamily h η P α m μ) θ))) := by
    intro Q' _ _ hQ' α
    have h1 := (hQ' α).1
    have h2 := (hQ' α).2
    show Nonempty (w.VanishingWeights sc (Q' α) ((P α).toBoundedStep h η)) ∧
      Nonempty (w.VanishingWeights sc (Q' α) (fun m μ => min ((P α).toBoundedStep h η m μ) θ)) ∧
      Nonempty (w.VanishingWeights sc (Q' α) (fun m μ => (P α).toBoundedStep h η m μ - θ)) ∧
      Nonempty (w.VanishingWeights sc (Q' α) ((1 / 2 : ℝ≥0) • ((P α).toBoundedStep h η + fun m μ => min ((P α).toBoundedStep h η m μ) θ)))
    refine ⟨(hsup _ (hWithinBounds α)).1 (Q' α) h1 h2, ?_, ?_, ?_⟩
    · rw [← hMinBoundedStep α]; exact (hsup _ (hMinWithinBounds α)).1 (Q' α) h1 h2
    · rw [← hSubBoundedStep α]; exact (hsup _ (hShiftValid α)).1 (Q' α) h1 h2
    · rw [← hStepAux α]; exact (hsup _ (hAverageWithinBounds α)).1 (Q' α) h1 h2
  have hfc : ∀ (n : ℕ) [NeZero n], lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : CellStableFamily w sc n (fun m μ => min (boundedStepFamily h η P α m μ) θ), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro n _ h1 h2 α
    show ∃ ζ : CellStableFamily w sc n (fun m μ => min ((P α).toBoundedStep h η m μ) θ), PrimePowerApproximation.CellApproximationBounds ζ
    rw [← hMinBoundedStep α]
    exact (hsup _ (hMinWithinBounds α)).2 n (hIndexLower3.trans h1) h2
  have hShiftEq4 : (fun α j μ => boundedStepFamily h η P α j μ - θ) = boundedStepFamily h η (excessWeights θ P) := by
    funext α
    exact (hSubBoundedStep α).symm
  have hApproxImp : ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
      PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (excessWeights θ P)) (cutOutInWeight θ s.y) lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
    intro δ hδ
    have h1 := hca (w := w) (sc := sc) (σ := σ) (q := q) (p := boundedStepFamily h η P) (lo := lo) (U := U) (δ := δ) (θ := θ)
      hT hCardSigmaLeTRoot hU hθ hLoShiftLe hAuxLogBound s.y hAllQPrime hfc hδ
    rw [hShiftEq4] at h1
    exact dominance_mono_upper_error le_rfl (by linarith) h1
  exact ⟨{ ζ := liftFamily, good := hGood3, y := cutOutInWeight θ s.y, rat := hShiftedYSpec, controlled_approx_of_same_point := hFamilyControlledApprox }, rfl, hApproxImp⟩

end ZetaTheory.WeightedStepFiberCompatibility
