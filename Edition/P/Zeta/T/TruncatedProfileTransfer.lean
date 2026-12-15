/- Reading edition
Proves existence of a transfer state for truncated profile families whose output is the
restriction of a scaled input and dominates the valuation with an added error.
-/

module

public import P.Zeta.R.RestrictedTransferErrorBound
public import P.Zeta.V.ValuationDominationOperations
public import P.Zeta.C.CutoutApproximationForExcessProfiles
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.C.CutOutCompatibilityLemmas
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.P.PathApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem exists_truncated_transfer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {K P' P : σ → WeightSystem} {q q₂ q₃ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ auxScale S₁ deltaR scaledRoot s : ℝ} (θ : ℝ≥0) (u : StructuralData w (∀ α, ZMod (q α))),
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).withinBounds m k₀ k₁) → (∀ α, (P' α).withinBounds m k₀ k₁) → (∀ α, (P α).withinBounds m k₀ k₁) → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ scaledRoot → scaledRoot ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, crossEnergy sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P α) ≤ scaledRoot ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 40 * Real.log sc.T ≤ U) →
    zc ≤ lo → lo + ((c : ℝ) + 60) * Real.log sc.T ≤ U →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, q₃ α ∣ q₂ α) → (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₂ α) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 20 * Real.log sc.T) →
    HasUniformPathApproximation u R D o → PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η K) u lo U δ →
    (∀ X : SampleDomain → ∀ α, ZMod (q α), Uniform2 X → norm2 ((cutOutInWeight θ u).Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, CellStableFamily w sc (q₂ α) (boundedStepFamily h η P' α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le liftAdd u (StructuralData.stack fun α => (ζ α).toStructuralData) (δ' * Real.sqrt (Fintype.card σ))) →
    AsympMonotone u S Λ e₀ →
    ApproxRegime auxScale S₁ deltaR → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * (θ + 1) * s * (1 + Real.log (s / deltaR)) + 3 ≤ S₁ → D + S₁ ^ 6 * Real.log auxScale ≤ auxScale / 10 ^ 9 →
    ∃ st : HasLocalProductExpansion w sc h η P q'' (D + 3 * S₁ ^ 6 * Real.log auxScale) (R + 20 * (θ + 1) * s * (1 + Real.log (s / deltaR)) + 3)
        (o + (2 * θ + 8) * deltaR)
        (Real.sqrt (transferErrorBound sc (∑ α, crossEnergy sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P α)) (Fintype.card σ) scaledRoot
          (δ + 3 * PrimePowerApproximation.lowDigitSum sc 4) (δ' + 4 * PrimePowerApproximation.lowDigitSum sc 4) e₀ Λ S / Fintype.card σ)),
      st.y = restrict2 1 q'' (cutOutInWeight θ u) ∧
        PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * PrimePowerApproximation.lowDigitSum sc 4) := by
  obtain ⟨costB, hcb⟩ := exists_restricted_dominating_state
  obtain ⟨cc, hcc⟩ := PrimePowerApproximation.controlled_approx_cutout_excess
  obtain ⟨costA, hca⟩ := PrimePowerApproximation.dominates_valuation_excess
  refine ⟨max (max costB cc) costA, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ K P' P q q₂ q₃ q'' Q _ _ _ _ _ R D o δ δ' S Λ e₀ auxScale S₁ deltaR scaledRoot s θ u
    hT he hsup hEveryAtom hPPrimeSpec hWithinBounds hθ hKP hPrimeLe hσ hOneLeScale5 hOneLeLevel hEstimate2 hU hq hLogSumLe3 hLogSumLeU hQTwoBounds2 hQTwoLeQAux hKappaLow hQThreeLeQTwoAux hLogQThreeLower hQComparison2
    hqLe6 hQ hwAux7 hValSub4 hNormBound hle hLiftComparison hParams14 hs1 hsS hLogQLe12 hRS hDLe2
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hOneLeTPow : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ hOneLeT
  have hTPowMono : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun hab => pow_le_pow_right₀ hOneLeT hab
  have hcast : ∀ {x y : ℝ} (n : ℕ), 0 ≤ x → x * sc.T ^ n ≤ y → x ≤ y :=
    fun n hx hxy => le_trans (le_mul_of_one_le_right hx (hOneLeTPow n)) hxy
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hQThreeLeQTwo2 : ∀ α, (q₃ α : ℝ) ≤ q₂ α := fun α => hcast _ (Nat.cast_nonneg _) (hQThreeLeQTwoAux α)
  have hLogQTwoBound : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have h1 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (hQTwoLeQAux α)
    have h2 := Real.log_le_log (hpos (q₂ α)) h1
    linarith [hq α]
  have hLogQThreeBound : ∀ α, Real.log (q₃ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q₃ α)) (hQThreeLeQTwo2 α)).trans (hLogQTwoBound α)
  have hLogQTwoLower : ∀ α, zc ≤ Real.log (q₂ α) := fun α =>
    (hLogQThreeLower α).trans (Real.log_le_log (hpos (q₃ α)) (hQThreeLeQTwo2 α))
  have hLogQUpper3 : ∀ α, Real.log (Q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [(hQ α).2]
  have hLogQLeTPow : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hLogQUpper3 α).trans hU
  have hQTwoTTenLeQ : ∀ α, (q₂ α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (hcast 4 (Nat.cast_nonneg _) (hQTwoLeQAux α)) (pow_nonneg hTPos.le _)) (hqLe6 α)
  have hQThreeTPowLeQTwo : ∀ α, (q₃ α : ℝ) * sc.T ^ cc ≤ q₂ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (hTPowMono ((le_max_right costB cc).trans (le_max_left _ _))) (Nat.cast_nonneg _)) (hQThreeLeQTwoAux α)
  have hTruncatePreservesBounds : ∀ X : σ → WeightSystem, (∀ α, (X α).withinBounds m k₀ k₁) → ∀ α, (cappedWeights θ X α).withinBounds m k₀ k₁ := by
    intro X hX α
    have hXAlpha := hX α
    simp only [WeightSystem.withinBounds] at hXAlpha ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hXAlpha
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      simp only [cappedWeights]
      exact min_le_min_right _ (h1 k hij)
    · intro j k
      simp only [cappedWeights]
      exact (min_le_left _ _).trans (h2 j k)
    · intro j k hj
      simp only [cappedWeights, h3 j k hj]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
    · intro j k hNonzero
      apply h4 j k
      intro h0
      apply hNonzero
      simp only [cappedWeights, h0]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  have hPPrimeConsequence := hTruncatePreservesBounds P' hPPrimeSpec
  have hKSubThetaEqP : ∀ α, (fun j μ => boundedStepFamily h η K α j μ - θ) = boundedStepFamily h η P α := by
    intro α; funext j μ
    simp only [boundedStepFamily, WeightSystem.toBoundedStep]
    split_ifs
    · exact hKP α j _
    · exact zero_tsub θ
  have hPPrimeSubThetaEqP : ∀ α, (fun j μ => boundedStepFamily h η P' α j μ - θ) = boundedStepFamily h η P α := by
    intro α; funext j μ
    simp only [boundedStepFamily, WeightSystem.toBoundedStep]
    split_ifs
    · exact hPrimeLe α j _
    · exact zero_tsub θ
  have hTruncateStepEqMin : ∀ (X : σ → WeightSystem) α, boundedStepFamily h η (cappedWeights θ X) α = fun j μ => min (boundedStepFamily h η X α j μ) θ := by
    intro X α; funext j μ
    simp only [boundedStepFamily, WeightSystem.toBoundedStep, cappedWeights]
    split_ifs
    · rfl
    · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm
  have hPPrimeAux := hTruncateStepEqMin P'
  have hPPrimeVanishing : ∀ α, Nonempty (w.VanishingWeights sc (Q α) (boundedStepFamily h η P' α)) := fun α =>
    (hsup _ (hPPrimeSpec α)).1 (Q α) (hQ α).1 (hLogQUpper3 α)
  have hMinVanishing3 : ∀ α, Nonempty (w.VanishingWeights sc (Q α) (fun j μ => min (boundedStepFamily h η P' α j μ) θ)) := fun α => by
    rw [← hPPrimeAux α]; exact (hsup _ (hPPrimeConsequence α)).1 (Q α) (hQ α).1 (hLogQUpper3 α)
  have hSubThetaVanishing : ∀ α, Nonempty (w.VanishingWeights sc (Q α) (fun j μ => boundedStepFamily h η P' α j μ - θ)) := fun α => by
    rw [hPPrimeSubThetaEqP α]; exact (hsup _ (hWithinBounds α)).1 (Q α) (hQ α).1 (hLogQUpper3 α)
  have hLogRangeSpec : ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : CellStableFamily w sc n (fun j μ => min (boundedStepFamily h η P' α j μ) θ), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro α n _ h1 h2
    rw [← hPPrimeAux α]
    exact (hsup _ (hPPrimeConsequence α)).2 n h1 h2
  have hex' : ∀ α, ∃ ζ : CellStableFamily w sc (q₂ α) (boundedStepFamily h η P' α), PrimePowerApproximation.CellApproximationBounds ζ := fun α =>
    (hsup _ (hPPrimeSpec α)).2 (q₂ α) (hLogQTwoLower α) (hLogQTwoBound α)
  choose ζ' hζ' using hex'
  have hLowDigitSumFourPos : 0 < PrimePowerApproximation.lowDigitSum sc 4 := by
    unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_pos_of_pos hTPos _
  have hSqrtSumSqEq : Real.sqrt (∑ _α : σ, PrimePowerApproximation.lowDigitSum sc 4 ^ 2) = PrimePowerApproximation.lowDigitSum sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq hLowDigitSumFourPos.le, mul_comm]
  have hTwoLeT : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have hAveragePreservesBounds : ∀ X : σ → WeightSystem, (∀ α, (X α).withinBounds m k₀ k₁) →
      ∀ α, WeightSystem.withinBounds (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) m k₀ k₁ := by
    intro X hX α
    have hXAlpha := hX α
    simp only [WeightSystem.withinBounds] at hXAlpha ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hXAlpha
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
    · intro j k
      have hp := h2 j k
      have hm : min (X α j k) θ ≤ 1 := (min_le_left _ _).trans hp
      calc (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
        _ = 1 := by norm_num
    · intro j k hj
      simp [h3 j k hj, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
    · intro j k hNonzero
      apply h4 j k
      intro h0
      apply hNonzero
      simp [h0, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have hAverageStepEq : ∀ (X : σ → WeightSystem) α, WeightSystem.toBoundedStep (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (boundedStepFamily h η X α + fun j μ => min (boundedStepFamily h η X α j μ) θ) := by
    intro X α; funext j μ
    simp only [WeightSystem.toBoundedStep, boundedStepFamily, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    split_ifs
    · rfl
    · simp [min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have hPPrimeSpecResult := hAveragePreservesBounds P' hPPrimeSpec
  have hAverageStepEq2 := hAverageStepEq P'
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q' α) (boundedStepFamily h η K α)) ∧
        Nonempty (w.VanishingWeights sc (Q' α) (fun m μ => min (boundedStepFamily h η K α m μ) θ)) ∧
        Nonempty (w.VanishingWeights sc (Q' α) (fun m μ => boundedStepFamily h η K α m μ - θ)) ∧
        Nonempty (w.VanishingWeights sc (Q' α)
          ((1 / 2 : ℝ≥0) • (boundedStepFamily h η K α + fun m μ => min (boundedStepFamily h η K α m μ) θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hsup _ (hEveryAtom α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_⟩
    · rw [← hTruncateStepEqMin K α]; exact (hsup _ (hTruncatePreservesBounds K hEveryAtom α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [hKSubThetaEqP α]; exact (hsup _ (hWithinBounds α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← hAverageStepEq K α]; exact (hsup _ (hAveragePreservesBounds K hEveryAtom α)).1 (Q' α) (hQ' α).1 (hQ' α).2
  have hQPrimeRangeSpec : ∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : CellStableFamily w sc q' (fun m μ => min (boundedStepFamily h η K α m μ) θ), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro q' _ h1 h2 α
    rw [← hTruncateStepEqMin K α]
    exact (hsup _ (hTruncatePreservesBounds K hEveryAtom α)).2 q' (hLogSumLe3.trans h1) h2
  have hLoAddLogLeU : lo + ((costA : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc : (costA : ℝ) ≤ ((max (max costB cc) costA : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have := mul_le_mul_of_nonneg_right hc hLogTNonneg
    linarith
  have hLogMarginLeU : ((costA : ℝ) + 30) * Real.log sc.T ≤ U := by
    obtain ⟨α⟩ := (inferInstance : Nonempty σ)
    have hc : (costA : ℝ) ≤ ((max (max costB cc) costA : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have h1 : sc.T ^ (max (max costB cc) costA) ≤ (q₂ α : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg hTPos.le _)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q₃ α)))) (hQThreeLeQTwoAux α)
    have h2 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (hQTwoLeQAux α)
    have h3 : Real.log (sc.T ^ (max (max costB cc) costA)) ≤ Real.log (q α) :=
      Real.log_le_log (pow_pos hTPos _) (h1.trans h2)
    rw [Real.log_pow] at h3
    have := mul_le_mul_of_nonneg_right hc hLogTNonneg
    linarith [hq α]
  have hApproxK := hca (p := boundedStepFamily h η K) hT hσ hU hθ hLoAddLogLeU hLogMarginLeU u hex hQPrimeRangeSpec hValSub4
  have hKSubThetaFunEq : (fun α j μ => boundedStepFamily h η K α j μ - θ) = boundedStepFamily h η P := by
    funext α; exact hKSubThetaEqP α
  have hShiftedApprox2 : PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) (cutOutInWeight θ u) lo (U - 10 * Real.log sc.T) (δ + 3 * PrimePowerApproximation.lowDigitSum sc 4) :=
    hKSubThetaFunEq ▸ hApproxK
  have hUpperFamilyStep : ∀ α (upperFamily : CellStableFamily w sc (q₂ α) (boundedStepFamily h η P α)), PrimePowerApproximation.CellApproximationBounds upperFamily →
      ControlledApprox (cutOutInWeight θ (ζ' α).toStructuralData) upperFamily.toStructuralData (PrimePowerApproximation.lowDigitSum sc 4) := by
    intro α
    set N : ℕ := ⌈sc.T ^ 10⌉₊ with hN
    have hN1 : sc.T ^ 10 ≤ (N : ℝ) := Nat.le_ceil _
    have hN2 : (N : ℝ) ≤ 2 * sc.T ^ 10 := by
      have := Nat.ceil_lt_add_one (pow_nonneg hTPos.le 10 : (0 : ℝ) ≤ sc.T ^ 10)
      linarith [hOneLeTPow 10]
    have hNPos : 0 < N := Nat.ceil_pos.mpr (pow_pos hTPos 10)
    haveI : NeZero (Q α * N) := ⟨Nat.mul_ne_zero (NeZero.ne _) hNPos.ne'⟩
    have hQAlphaPos := hpos (Q α)
    have hNCastPos : (0 : ℝ) < N := by exact_mod_cast hNPos
    have hQTTenLeQN : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * N : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_left hN1 hQAlphaPos.le
    have hLogNBound : Real.log (N : ℝ) ≤ Real.log 2 + 10 * Real.log sc.T := by
      calc Real.log (N : ℝ) ≤ Real.log (2 * sc.T ^ 10) := Real.log_le_log hNCastPos hN2
        _ = Real.log 2 + 10 * Real.log sc.T := by
          rw [Real.log_mul (by norm_num) (pow_pos hTPos 10).ne', Real.log_pow]; push_cast; ring
    have hLogTwoLeLogT : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hTwoLeT
    have hLogQMulNBound : Real.log ((Q α * N : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
      rw [Nat.cast_mul, Real.log_mul hQAlphaPos.ne' hNCastPos.ne']
      linarith [(hQ α).2]
    have hLoLeLogQN : lo ≤ Real.log ((Q α * N : ℕ) : ℝ) := by
      have hOneLeN6 : (1 : ℝ) ≤ N := by exact_mod_cast hNPos
      rw [Nat.cast_mul, Real.log_mul hQAlphaPos.ne' hNCastPos.ne']
      linarith [(hQ α).1, Real.log_nonneg hOneLeN6]
    have hPPrimeVanishingQN : Nonempty (w.VanishingWeights sc (Q α * N) (boundedStepFamily h η P' α)) :=
      (hsup _ (hPPrimeSpec α)).1 (Q α * N) hLoLeLogQN hLogQMulNBound
    have hMinVanishingQN : Nonempty (w.VanishingWeights sc (Q α * N) (fun j μ => min (boundedStepFamily h η P' α j μ) θ)) := by
      rw [← hPPrimeAux α]; exact (hsup _ (hPPrimeConsequence α)).1 (Q α * N) hLoLeLogQN hLogQMulNBound
    have hfH : Nonempty (w.VanishingWeights sc (Q α)
        ((1 / 2 : ℝ≥0) • (boundedStepFamily h η P' α + fun j μ => min (boundedStepFamily h η P' α j μ) θ))) := by
      rw [← hAverageStepEq2 α]; exact (hsup _ (hPPrimeSpecResult α)).1 (Q α) (hQ α).1 (hLogQUpper3 α)
    have hAverageFamilyExists : ∃ averagedWeights : CellStableFamily w sc (q₂ α)
        ((1 / 2 : ℝ≥0) • (boundedStepFamily h η P' α + fun j μ => min (boundedStepFamily h η P' α j μ) θ)), PrimePowerApproximation.CellApproximationBounds averagedWeights := by
      rw [← hAverageStepEq2 α]; exact (hsup _ (hPPrimeSpecResult α)).2 (q₂ α) (hLogQTwoLower α) (hLogQTwoBound α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => boundedStepFamily h η P' α j μ - θ) = b →
        ∀ upperFamily : CellStableFamily w sc (q₂ α) b, PrimePowerApproximation.CellApproximationBounds upperFamily → ControlledApprox (cutOutInWeight θ (ζ' α).toStructuralData) upperFamily.toStructuralData (PrimePowerApproximation.lowDigitSum sc 4) := by
      intro b hb upperFamily hBAux
      subst hb
      obtain ⟨zeta, hZetaSpec⟩ := hLogRangeSpec α (q₂ α) (hLogQTwoLower α) (hLogQTwoBound α)
      exact hcc (w := w) (sc := sc) (q := q₂ α) (q' := q₃ α) (Q := Q α) (a := boundedStepFamily h η P' α) (θ := θ)
        hT hθ (hKappaLow α) (hQThreeTPowLeQTwo α) (hQTwoTTenLeQ α) (hLogQLeTPow α) (hPPrimeVanishing α) (hMinVanishing3 α) (hSubThetaVanishing α)
        (hLogRangeSpec α (q₃ α) (hLogQThreeLower α) (hLogQThreeBound α)) (Q₂ := Q α * N) hQTTenLeQN (hLogQMulNBound.trans hU) hPPrimeVanishingQN hMinVanishingQN hfH hAverageFamilyExists
        (hζ' α) hZetaSpec hBAux
    exact key _ (hPPrimeSubThetaEqP α)
  have hZetaTransfer : ∀ ζ : ∀ α, CellStableFamily w sc (q₂ α) (boundedStepFamily h η P α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le liftAdd (cutOutInWeight θ u) (StructuralData.stack fun α => (ζ α).toStructuralData)
        ((δ' + 4 * PrimePowerApproximation.lowDigitSum sc 4) * Real.sqrt (Fintype.card σ)) := by
    intro ζ hζ
    have h1 := le_smoothing (hle ζ' hζ') θ
    have hStackRelation : ControlledApprox (cutOutInWeight θ (StructuralData.stack fun α => (ζ' α).toStructuralData)) (StructuralData.stack fun α => (ζ α).toStructuralData)
        (PrimePowerApproximation.lowDigitSum sc 4 * Real.sqrt (Fintype.card σ)) := by
      intro X hX
      rw [zeroSet_stack_comm θ (fun α => (ζ' α).toStructuralData) X hX, ← hSqrtSumSqEq]
      exact (ControlledApprox.stack (e := fun _ => PrimePowerApproximation.lowDigitSum sc 4) fun α => hUpperFamilyStep α (ζ α) (hζ α)) X hX
    refine le_mono_error2 (le_of_close_right h1 hStackRelation) ?_
    have h0 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 4 * Real.sqrt (Fintype.card σ) := mul_nonneg hLowDigitSumFourPos.le (Real.sqrt_nonneg _)
    have e : (δ' + 4 * PrimePowerApproximation.lowDigitSum sc 4) * Real.sqrt (Fintype.card σ) =
        δ' * Real.sqrt (Fintype.card σ) + 4 * (PrimePowerApproximation.lowDigitSum sc 4 * Real.sqrt (Fintype.card σ)) := by ring
    rw [e]
    linarith
  have hDeltaRPos : 0 < deltaR := lt_of_lt_of_le (one_div_pos.mpr (by linarith [hParams14.hBase3])) hParams14.lo_le2
  have hOneAddLogRatioNonneg : 0 ≤ 1 + Real.log (s / deltaR) := by
    have h1 : 1 ≤ s / deltaR := (one_le_div hDeltaRPos).mpr (le_trans hParams14.hInvLeOne hs1)
    have := Real.log_nonneg h1
    linarith
  have hThetaLeOne : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hThetaNonneg : (0 : ℝ) ≤ θ := θ.2
  have hp1 : 0 ≤ (θ : ℝ) * s * (1 + Real.log (s / deltaR)) := mul_nonneg (mul_nonneg hThetaNonneg (by linarith)) hOneAddLogRatioNonneg
  have hp2 : 0 ≤ s * (1 + Real.log (s / deltaR)) := mul_nonneg (by linarith) hOneAddLogRatioNonneg
  have hThetaLogProductEq : 20 * ((θ : ℝ) + 1) * s * (1 + Real.log (s / deltaR)) =
      20 * ((θ : ℝ) * s * (1 + Real.log (s / deltaR))) + 20 * (s * (1 + Real.log (s / deltaR))) := by ring
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * s * (1 + Real.log (s / deltaR)) + 1 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / deltaR)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / deltaR))) := by ring
    linarith
  have hSOnePowSixMulLogNonneg : 0 ≤ S₁ ^ 6 * Real.log auxScale :=
    mul_nonneg (pow_nonneg (by linarith [hParams14.hBase3]) _) (Real.log_nonneg (by linarith [hParams14.hHundredLe7]))
  have hD : D ≤ auxScale / 10 ^ 9 := by linarith
  have hH : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ s ^ 2 := by
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    exact hLogQLe12
  have hThetaEstimate := pathApprox_smoothing hParams14 θ (hThetaLeOne.trans (by linarith)) hs1 hsS hH hR hR' hD hwAux7
  have hELeInvTFinalCost : sc.e ≤ (sc.T ^ costB)⁻¹ := le_trans he (inv_anti₀ (pow_pos hTPos _) (hTPowMono ((le_max_left costB cc).trans (le_max_left _ _))))
  have hRb : R + 20 * θ * s * (1 + Real.log (s / deltaR)) + 1 + 20 * s * (1 + Real.log (s / deltaR)) + 2 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / deltaR)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / deltaR))) := by ring
    have hLogProductAssoc : 20 * s * (1 + Real.log (s / deltaR)) = 20 * (s * (1 + Real.log (s / deltaR))) := by ring
    linarith
  have hAdjustedRange : HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U - 10 * Real.log sc.T + 30 * Real.log sc.T) zc := by
    intro X hX
    exact ⟨fun Q' _ h1 h2 => (hsup X hX).1 Q' h1 (by linarith), fun q' _ h1 h2 => (hsup X hX).2 q' h1 (by linarith)⟩
  have hAdjustedULeRoot : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hqb : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U - 10 * Real.log sc.T := fun α => by
    linarith [hq α]
  have hQb : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
    fun α => ⟨(hQ α).1, by linarith [(hQ α).2]⟩
  obtain ⟨st, hStateBound, hStateSpec⟩ := hcb (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (P := P) (q := q) (q₂ := q₂) (q'' := q'') (Q := Q)
    (R := R + 20 * θ * s * (1 + Real.log (s / deltaR)) + 1) (D := D + S₁ ^ 6 * Real.log auxScale)
    (o := o + (2 * θ + 3) * deltaR) (δ := δ + 3 * PrimePowerApproximation.lowDigitSum sc 4) (δ' := δ' + 4 * PrimePowerApproximation.lowDigitSum sc 4) (S := S) (Λ := Λ)
    (e₀ := e₀) (auxScale := auxScale) (S₁ := S₁) (deltaR := deltaR) (scaledRoot := scaledRoot) (s := s)
    (cutOutInWeight θ u) hT hELeInvTFinalCost hAdjustedRange hWithinBounds hσ hOneLeScale5 hOneLeLevel hEstimate2 hAdjustedULeRoot hqb hQTwoBounds2 hQTwoLeQAux hQComparison2 hqLe6 hQb hThetaEstimate hShiftedApprox2 hNormBound hZetaTransfer
    (asympMonotone_zeroSet θ hLiftComparison) hParams14 hs1 hsS hLogQLe12 hRb hDLe2
  have hApproximationLeLevelFour : PrimePowerApproximation.thirdOrderTolerance sc ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
    unfold PrimePowerApproximation.thirdOrderTolerance PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hStateApprox : PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * PrimePowerApproximation.lowDigitSum sc 4) := by
    intro Q' _ h1 h2 J
    have h2' : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
      fun α => ⟨(h2 α).1, by linarith [(h2 α).2]⟩
    exact le_mono_error2 (hStateSpec Q' h1 h2' J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨{ ζ := st.ζ, good := st.good, y := st.y, rat := ?_, controlled_approx_of_same_point := st.controlled_approx_of_same_point }, hStateBound, hStateApprox⟩
  have hr := st.rat
  convert hr using 1 <;> ring

end ZetaTheory.SieveParams
