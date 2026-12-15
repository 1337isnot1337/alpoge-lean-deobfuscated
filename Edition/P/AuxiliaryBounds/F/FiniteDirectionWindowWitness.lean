/- Reading edition
Constructs a witness for a nondegenerate modular pair and at least three projective
directions, with error parameter 10M² times the sum of reciprocal cardinality and δ.
-/

module
public import P.AuxiliaryBounds.C.CombinedTestFamilyEstimates
public import P.AuxiliaryBounds.L.LogarithmicInnerProductEstimates
public import P.AuxiliaryBounds.P.ProfileStepInterlacingAndExcess

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration ZeroEstimates.LogInnerProduct

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (system : Scheme2 D)


theorem exists_finite_direction_witness (hw : StandardWindowConventions) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ProfileHypotheses t lam e S k i₀ n om) {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 firstCoord secondCoord))
    {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) :
    Nonempty (CombinedTestEstimate system n firstCoord secondCoord t lam e k om N' (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) δ) := by
  classical
  have hTPos : 0 < t := h.t_pos
  have hpos : ∀ μ ∈ admissibleInterval p, 0 < μ := fun μ hμ => one_pos.trans (mem_window_bounds hw hμ).1
  have hLogPNonneg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hng : (i₀ : ℝ) + 3 ≤ n := by
    have h1 := h.hNBound5
    have h2 : 0 < 1 / (2 * e) := by have := h.tPowInvPos; positivity
    linarith
  have hi₀ : i₀ ≤ n := by exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith [(Nat.cast_nonneg i₀ : (0 : ℝ) ≤ i₀)] : (1 : ℝ) ≤ n)
  set tt : ℝ≥0 := t.toNNReal with htt2
  have hTtCast : (tt : ℝ) = t := Real.coe_toNNReal t hTPos.le
  obtain ⟨hpS, hQ, hPairAux, hPairFinal⟩ := first_profiles_decreasing h
  obtain ⟨-, -, hSRel, -⟩ := second_profiles_decreasing h
  obtain ⟨hAuxLeft, hAuxRight⟩ := aux_profiles_decreasing h
  obtain ⟨hLimitEq, hCLarge, hLimitAux, haN⟩ := LogIntegration.profiles_isDecreasing h
  have hom : IsDecreasingProfile n om := isDecreasingProfile_mono h.toBoundedStep hi₀
  obtain ⟨boundC, hBc⟩ := hSRel.2.1
  obtain ⟨setB, hPBound⟩ := hpS.2.1
  have hRhoCastLeT : ∀ μ, (LogIntegration.rho2 t μ : ℝ) ≤ t := fun μ => by
    simp only [LogIntegration.rho2, Real.coe_toNNReal']; exact max_le (min_le_right _ _) hTPos.le
  have hRhoLeTt : ∀ μ, LogIntegration.rho2 t μ ≤ tt := fun μ => Real.toNNReal_le_toNNReal (min_le_right _ _)
  have hRhoCastLeMu : ∀ μ ∈ admissibleInterval p, (LogIntegration.rho2 t μ : ℝ) ≤ μ := fun μ hμ => by
    simp only [LogIntegration.rho2, Real.coe_toNNReal']; exact max_le (min_le_left _ _) (hpos μ hμ).le
  have hRhoMeasurable : Measurable (LogIntegration.rho2 t) := (measurable_id.min measurable_const).real_toNNReal
  have hTMulEqMin : ∀ μ, 0 < μ → t * ProfileSteps.tShift t μ = min μ t := fun μ hμ => by
    simp only [ProfileSteps.tShift, clippedRamp, max_eq_left hμ.le]
    rw [mul_min_of_nonneg _ _ hTPos.le, mul_one, mul_div_cancel₀ _ hTPos.ne', min_comm]
  have hFactorNonneg : ∀ μ, 0 ≤ ProfileSteps.tShift t μ := fun μ => by
    simp only [ProfileSteps.tShift, clippedRamp]; exact le_min zero_le_one (div_nonneg (le_max_right _ _) hTPos.le)
  have hτ1 : ∀ m, ∀ μ ∈ admissibleInterval p, ((pS t lam e om n m μ - qStep t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hp, hq, -⟩ := int_step_coe_eqs h (hpos μ hμ) m
    have h1 := ExceptionRate.parameter_upper_bound (profile_hypothesis_holds h (hpos μ hμ)) m
    have h2 := hFactorNonneg μ
    have h3 : pS t lam e om n m μ ≤ qStep t lam e om n m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast; rw [hp, hq]; unfold ExceptionRate.p; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have hQLePS : ∀ m, ∀ μ ∈ admissibleInterval p, qStep t lam e om n m μ ≤ pS t lam e om n m μ :=
    fun m μ hμ => (profile_monotone_bounds h m (hpos μ hμ)).1.1
  have hWindowComparison : ∀ m, ∀ μ ∈ admissibleInterval p, sideLengthProfile e om m μ ≤ boundedXProfile t lam e om m μ :=
    fun m μ hμ => (profile_monotone_bounds h m (hpos μ hμ)).2.2.2.1
  have hb1 : ∀ m, ∀ μ ∈ admissibleInterval p, ((boundedXProfile t lam e om m μ - sideLengthProfile e om m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hX, hY⟩ := aux_profiles_coe_eq t lam e om m μ
    obtain ⟨h1, h2⟩ := ExceptionRate.average_gap_bounds (profile_hypothesis_holds h (hpos μ hμ)) m
    have h3 : boundedXProfile t lam e om m μ ≤ sideLengthProfile e om m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast
      simp only [boundedXProfile, sideLengthProfile]; rw [hX, hY]; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have hScaledThreshold : ∀ R : ℝ, R ≤ n * (t * 1 * Real.log p) →
      4 * n * (N'.card : ℝ)⁻¹ * R + δ ≤ t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) := by
    intro R hR
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have h1 : (n : ℝ) * R ≤ t * M ^ 2 := by
      calc (n : ℝ) * R ≤ n * (n * (t * 1 * Real.log p)) := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n)
        _ = t * (n * (n * Real.log p)) := by ring
        _ ≤ t * (M * M) := mul_le_mul_of_nonneg_left
            (mul_le_mul hn hnp (mul_nonneg (Nat.cast_nonneg n) hLogPNonneg) (by linarith)) hTPos.le
        _ = t * M ^ 2 := by ring
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h2 : 1 ≤ t * M ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    nlinarith [mul_nonneg hc (by linarith : (0 : ℝ) ≤ t * M ^ 2), mul_le_mul_of_nonneg_right h2 hδ.le]
  have hUnitThreshold : ∀ g : ℝ, g ≤ n * (1 * 1 * Real.log p) →
      (N'.card : ℝ)⁻¹ * √(2 * g) + δ ≤ 10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ) := by
    intro g hg
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h1 : √(2 * g) ≤ 10 * M ^ 2 := by
      calc √(2 * g) ≤ √((10 * M ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 10 * M ^ 2 := Real.sqrt_sq (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_right hM2 hδ.le]
  have hDiffPairBound : blockMinGram p n (pS t lam e om n - qStep t lam e om n) (pS t lam e om n - qStep t lam e om n) ≤
      n * (1 * 1 * Real.log p) := sum_logInner_cutOut_le zero_le_one zero_le_one hτ1 hτ1
  have hgb : blockMinGram p n (boundedXProfile t lam e om - sideLengthProfile e om) (boundedXProfile t lam e om - sideLengthProfile e om) ≤
      n * (1 * 1 * Real.log p) := sum_logInner_cutOut_le zero_le_one zero_le_one hb1 hb1
  let rhoScale : ℕ → ℝ → ℝ≥0 := fun m μ =>
    if qStep t lam e om n m μ < pS t lam e om n m μ then tt * (rStep t lam e om n m μ - sStep t lam e om n m μ) else 0
  have hLtImpliesMLtN : ∀ m μ, qStep t lam e om n m μ < pS t lam e om n m μ → m < n := by
    intro m μ hlt
    by_contra hm
    rw [hpS.2.2.2 m (not_lt.1 hm)] at hlt
    exact (not_lt_zero hlt)
  have hRhoScaleLeMin : ∀ m, ∀ μ ∈ admissibleInterval p, (rhoScale m μ : ℝ) ≤ min μ t := by
    intro m μ hμ
    have hμ0 := hpos μ hμ
    by_cases hlt : qStep t lam e om n m μ < pS t lam e om n m μ
    · have hm := hLtImpliesMLtN m μ hlt
      obtain ⟨hp, hq, hx, -⟩ := int_step_coe_eqs h hμ0 m
      obtain ⟨hFirstEstimate, hSecondEstimate, -⟩ := hx hm
      have hxy := (profile_monotone_bounds h m hμ0).2.1.1
      have hτ : 0 < ExceptionRate.tau2 e (ProfileSteps.tShift t μ) (ProfileSteps.lamShift lam μ) (ProfileSteps.realProfile om μ) m := by
        have : (qStep t lam e om n m μ : ℝ) < pS t lam e om n m μ := by exact_mod_cast hlt
        rw [hp, hq] at this; unfold ExceptionRate.p at this; linarith
      obtain ⟨-, hd⟩ := ExceptionRate.kappa_eq_and_d_le_of_tau_pos (profile_hypothesis_holds h hμ0) m hm hτ
      have hRhoScaleCastEq : (rhoScale m μ : ℝ) = t * ((rStep t lam e om n m μ : ℝ) - sStep t lam e om n m μ) := by
        simp only [rhoScale, hlt, ↓reduceIte]; push_cast [NNReal.coe_sub hxy, hTtCast]; ring
      rw [hRhoScaleCastEq, ← hTMulEqMin μ hμ0, hFirstEstimate, hSecondEstimate]
      unfold ExceptionRate.d at hd
      exact mul_le_mul_of_nonneg_left hd hTPos.le
    · simp only [rhoScale, hlt, ↓reduceIte, NNReal.coe_zero]; exact le_min hμ0.le hTPos.le
  have hRhoScaleMeasurable : ∀ m, Measurable (rhoScale m) := fun m =>
    Measurable.ite (measurableSet_lt (hQ.1 m) (hpS.1 m))
      (measurable_const.mul ((hPairAux.1 m).sub (hPairFinal.1 m))) measurable_const
  let scaledUpper : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • scaleProfile t lam e om n else tt • rStep t lam e om n
  let scaledLower : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • lowerStageProfile t lam e om n else tt • sStep t lam e om n
  let rhoFamily : Bool → ℕ → ℝ → ℝ≥0 := fun j m => bif j then LogIntegration.rho2 t else rhoScale m
  have hStrictComparison : ∀ j m, ∀ μ ∈ admissibleInterval p, qStep t lam e om n m μ < pS t lam e om n m μ →
      scaledLower j m μ + rhoFamily j m μ ≤ scaledUpper j m μ := by
    intro j m μ hμ hlt
    have hμ0 := hpos μ hμ
    have hm := hLtImpliesMLtN m μ hlt
    cases j
    · show tt * sStep t lam e om n m μ + rhoScale m μ ≤ tt * rStep t lam e om n m μ
      have hxy := (profile_monotone_bounds h m hμ0).2.1.1
      simp only [rhoScale, hlt, ↓reduceIte]
      rw [← mul_add, add_tsub_cancel_of_le hxy]
    · show tt * lowerStageProfile t lam e om n m μ + LogIntegration.rho2 t μ ≤ tt * scaleProfile t lam e om n m μ
      obtain ⟨-, -, hx, ha⟩ := int_step_coe_eqs h hμ0 m
      have hc := (hx hm).2.2.2.2
      have haS := ha hm.le
      have hτ := ExceptionRate.parameter_upper_bound (profile_hypothesis_holds h hμ0) m
      have hThresholdEq2 : scaleProfile t lam e om n m μ = upperStageProfile t lam e om n m μ := by simp [scaleProfile, hm]
      have hr : (LogIntegration.rho2 t μ : ℝ) = min μ t := by
        simp only [LogIntegration.rho2, Real.coe_toNNReal']; exact max_eq_left (le_min hμ0.le hTPos.le)
      rw [← NNReal.coe_le_coe]; push_cast
      rw [hThresholdEq2, hTtCast, hc, haS, hr, ← hTMulEqMin μ hμ0]
      have := mul_le_mul_of_nonneg_left hτ hTPos.le
      simp only [ExceptionRate.a', ExceptionRate.c', ExceptionRate.p]
      nlinarith
  have hThresholdCases : ∀ j, (∃ t0 : ℝ≥0, ∀ m, ∀ μ ∈ admissibleInterval p, rhoFamily j m μ ≤ t0 ∧ t0 ≤ scaledUpper j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ admissibleInterval p, scaledLower j m μ ≤ scaledUpper j m μ ∧ scaledUpper j (m + 1) μ ≤ scaledLower j m μ := by
    intro j
    cases j
    · right
      intro m μ hμ
      have hi := (profile_monotone_bounds h m (hpos μ hμ)).2.1
      exact ⟨mul_le_mul_of_nonneg_left hi.1 (by positivity), mul_le_mul_of_nonneg_left hi.2 (by positivity)⟩
    · left
      refine ⟨tt, fun m μ hμ => ⟨hRhoLeTt μ, ?_⟩⟩
      show tt ≤ tt * scaleProfile t lam e om n (n - 1) μ
      have hμ0 := hpos μ hμ
      have hlt : n - 1 < n := by omega
      obtain ⟨hp, hq, -, ha⟩ := int_step_coe_eqs h hμ0 (n - 1)
      have hLastIndexEstimate := (ExceptionRate.cumulative_bounds_and_interlacing (profile_hypothesis_holds h hμ0) (n - 1)).1
      have h1 : 1 ≤ scaleProfile t lam e om n (n - 1) μ := by
        have hThresholdEq2 : scaleProfile t lam e om n (n - 1) μ = upperStageProfile t lam e om n (n - 1) μ := by simp [scaleProfile, hlt]
        rw [hThresholdEq2, ← NNReal.coe_le_coe, ha hlt.le]
        simp only [ExceptionRate.a', ProfileSteps.realProfile, NNReal.coe_one]
        have := (om (n - 1) μ).2
        linarith
      exact le_mul_of_one_le_right (by positivity) h1
  obtain ⟨η₁, hFinSupp, hFix, hVanishingAux, hWeightAux, hpos₁, hSupportAux, hSizeAux, hDegreeAux⟩ :=
    exists_cone_section system hw hN' (A := pS t lam e om n) (C := qStep t lam e om n) hpS hQ
      (fun m μ hμ => (profile_monotone_bounds h m (hpos μ hμ)).1) hE hδ scaledUpper scaledLower rhoFamily
      (fun j => by cases j; exacts [isDecreasingProfile_smul11 hPairAux tt, isDecreasingProfile_smul11 haN tt])
      (fun j => by cases j; exacts [isDecreasingProfile_smul11 hPairFinal tt, isDecreasingProfile_smul11 hSRel tt])
      (fun j m => by
        cases j
        exacts [⟨hRhoScaleMeasurable m, fun μ hμ => (hRhoScaleLeMin m μ hμ).trans (min_le_left _ _)⟩, ⟨hRhoMeasurable, hRhoCastLeMu⟩])
      hStrictComparison hThresholdCases
  have hUnitComparison : ∀ (_ : Unit) m, ∀ μ ∈ admissibleInterval p, sideLengthProfile e om m μ < boundedXProfile t lam e om m μ →
      blockMinGram_split_bound t om m μ + LogIntegration.rho2 t μ ≤ scaledShiftedProfile t om n m μ := by
    intro _ m μ _ hlt
    have hm : m < n := by
      by_contra hm
      rw [show boundedXProfile t lam e om m = 0 from hAuxLeft.2.2.2 m (not_lt.1 hm)] at hlt
      exact not_lt_zero hlt
    calc blockMinGram_split_bound t om m μ + LogIntegration.rho2 t μ ≤ tt * om m μ + tt := add_le_add le_rfl (hRhoLeTt μ)
      _ = scaledShiftedProfile t om n m μ := by simp [scaledShiftedProfile, hm, mul_add, tt]
  obtain ⟨η₂, hFinite, hFixedAux, hVanishing, hWeightBound, hpos₂, hSupportBound, hDegreeBound, hTotalDegLe⟩ :=
    exists_cone_section system hw hN' (A := boundedXProfile t lam e om) (C := sideLengthProfile e om) (J := Unit) hAuxLeft hAuxRight
      (fun m μ hμ => (profile_monotone_bounds h m (hpos μ hμ)).2.2.2) hE hδ
      (fun _ => scaledShiftedProfile t om n) (fun _ => blockMinGram_split_bound t om) (fun _ _ => LogIntegration.rho2 t)
      (fun _ => hLimitEq) (fun _ => hCLarge) (fun _ _ => ⟨hRhoMeasurable, hRhoCastLeMu⟩) hUnitComparison
      (fun _ => Or.inl ⟨tt, fun m μ _ => ⟨hRhoLeTt μ, by
        show tt ≤ scaledShiftedProfile t om n (n - 1) μ
        rw [show scaledShiftedProfile t om n (n - 1) μ = tt * (om (n - 1) μ + 1) from by simp [scaledShiftedProfile, (by omega : n - 1 < n), tt]]
        exact le_mul_of_one_le_right (by positivity) le_add_self⟩⟩)
  refine ⟨⟨⟨η₁, hFinSupp, hFix, fun s => (hVanishingAux s).trans (hUnitThreshold _ hDiffPairBound), hWeightAux, hpos₁, hSupportAux, hSizeAux⟩,
    ⟨η₂, hFinite, hFixedAux, fun s => (hVanishing s).trans (hUnitThreshold _ hgb), hWeightBound, hpos₂, hSupportBound, hDegreeBound⟩, ?_, ?_, ?_⟩⟩
  · intro s hs L L' hF
    have hLLPrimeNondeg := nondegenerate_of_lift hE hF
    have key := hDegreeAux {s} (Finset.disjoint_singleton_left.2 hs) (fun _ => true) (fun _ => L) (fun _ => L')
      (fun v hWitness => by rw [Finset.mem_singleton.1 hWitness]; exact hF)
    simp only [Finset.map_singleton, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at key
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : blockMinGram p n (scaledUpper true + scaledLower true) (qStep t lam e om n) =
          t * blockMinGram p n (fun i μ => scaleProfile t lam e om n i μ + lowerStageProfile t lam e om n i μ) (qStep t lam e om n) := by
        have := blockMinGram_add_left (p := p) n tt (scaleProfile t lam e om n) (lowerStageProfile t lam e om n) (qStep t lam e om n)
        rw [hTtCast] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (scaledLower true m + rhoFamily true m))
            (ZeroEstimates.cut2 p (pS t lam e om n m - qStep t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (lowerStageProfile t lam e om n m)) (ZeroEstimates.cut2 p (tauProfile t lam e om n m)) +
            ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (LogIntegration.rho2 t)) (ZeroEstimates.cut2 p (tauProfile t lam e om n m)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have := log_inner_cut_out_add (p := p) (f := tt • lowerStageProfile t lam e om n m) (g := LogIntegration.rho2 t)
          (h := tauProfile t lam e om n m) ((hSRel.1 m).const_smul tt) hRhoMeasurable ((hpS.1 m).sub (hQ.1 m))
          ⟨tt * boundC, fun μ => mul_le_mul_of_nonneg_left (hBc m μ) (by positivity)⟩ ⟨tt, hRhoLeTt⟩
          ⟨setB, fun μ => tsub_le_self.trans (hPBound m μ)⟩
        rw [logInner_cutOut_smul_left, hTtCast] at this; exact this
      have hExpEqPow2 : ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (rhoFamily true m))
            (ZeroEstimates.cut2 p (pS t lam e om n m - qStep t lam e om n m)) =
          ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (LogIntegration.rho2 t)) (ZeroEstimates.cut2 p (tauProfile t lam e om n m)) := rfl
      have hSumSplit5 : ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, ((pS t lam e om n m μ : ℝ) - qStep t lam e om n m μ) * μ ∂logMeasure p =
          ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (tauProfile t lam e om n m)) (ZeroEstimates.cut2 p identityProfile) :=
        Finset.sum_congr rfl fun m _ => (logInner_cutOut_sub_identity_eq_integral hw (hQLePS m)).symm
      have hTerm9 := LogIntegration.logInner_rho_tau_eq_identity (p := p) hw h
      have hR := sum_logInner_cutOut_le (p := p) (n := n) (f := fun _ => LogIntegration.rho2 t) (g := tauProfile t lam e om n)
        hTPos.le zero_le_one (fun _ μ _ => hRhoCastLeT μ) hτ1
      have := hScaledThreshold _ hR
      rw [e1, e2, hExpEqPow2, hSumSplit5]
      unfold LogIntegration.shiftedProfile
      linarith
    · congr 1; funext v
      show layeredDigitSum system n (tt • scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (tt • lowerStageProfile t lam e om n) L' =
        tt • (layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L')
      rw [layeredDigitSum_smul system haN tt (nondegenerate_of_pair_left hLLPrimeNondeg), layeredDigitSum_smul system hSRel tt (nondegenerate_of_pair_right hLLPrimeNondeg), smul_box]
  · intro N hN hcard L L' hF
    have key := hDegreeAux N hN (fun _ => false) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : blockMinGram p n (scaledUpper false + scaledLower false) (qStep t lam e om n) =
          t * blockMinGram p n (fun i μ => rStep t lam e om n i μ + sStep t lam e om n i μ) (qStep t lam e om n) := by
        have := blockMinGram_add_left (p := p) n tt (rStep t lam e om n) (sStep t lam e om n) (qStep t lam e om n)
        rw [hTtCast] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (scaledLower false m + rhoFamily false m))
            (ZeroEstimates.cut2 p (pS t lam e om n m - qStep t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (rStep t lam e om n m)) (ZeroEstimates.cut2 p (tauProfile t lam e om n m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [show t * weightInner p (ZeroEstimates.cut2 p (rStep t lam e om n m)) (ZeroEstimates.cut2 p (tauProfile t lam e om n m)) =
          weightInner p (ZeroEstimates.cut2 p (tt • rStep t lam e om n m)) (ZeroEstimates.cut2 p (tauProfile t lam e om n m)) by rw [logInner_cutOut_smul_left, hTtCast]]
        refine logInner_cutOut_congr fun μ hμ => ?_
        show (tt * sStep t lam e om n m μ + rhoScale m μ) * (pS t lam e om n m μ - qStep t lam e om n m μ) =
          (tt * rStep t lam e om n m μ) * (pS t lam e om n m μ - qStep t lam e om n m μ)
        by_cases hlt : qStep t lam e om n m μ < pS t lam e om n m μ
        · have hxy := (profile_monotone_bounds h m (hpos μ hμ)).2.1.1
          simp only [rhoScale, hlt, ↓reduceIte]
          rw [← mul_add, add_tsub_cancel_of_le hxy]
        · rw [tsub_eq_zero_of_le (not_lt.1 hlt), mul_zero, mul_zero]
      have hExpEqPow2 : ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (rhoFamily false m))
            (ZeroEstimates.cut2 p (pS t lam e om n m - qStep t lam e om n m)) =
          ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (rhoScale m)) (ZeroEstimates.cut2 p (tauProfile t lam e om n m)) := rfl
      have hSumSplit5 : ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, ((pS t lam e om n m μ : ℝ) - qStep t lam e om n m μ) * μ ∂logMeasure p =
          ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (tauProfile t lam e om n m)) (ZeroEstimates.cut2 p identityProfile) :=
        Finset.sum_congr rfl fun m _ => (logInner_cutOut_sub_identity_eq_integral hw (hQLePS m)).symm
      have hTerm9 := LogIntegration.scaled_model_integral_eq (p := p) hw h
      have hR := sum_logInner_cutOut_le (p := p) (n := n) (f := rhoScale) (g := tauProfile t lam e om n) hTPos.le zero_le_one
        (fun m μ hμ => (hRhoScaleLeMin m μ hμ).trans (min_le_right _ _)) hτ1
      have h6 := mul_le_mul_of_nonneg_left (hScaledThreshold _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.hLamEq7]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, hExpEqPow2, hSumSplit5]
      linarith
    · refine nondegenerate_of_mem fun v hWitness => ?_
      have hLLPrimeNondeg := nondegenerate_of_lift hE (hF v hWitness)
      simp only [ImportedGap.invFun_projective_embedding]
      show layeredDigitSum system n (tt • rStep t lam e om n) (L v) ⊞₂ layeredDigitSum system n (tt • sStep t lam e om n) (L' v) =
        tt • (layeredDigitSum system n (rStep t lam e om n) (L v) ⊞₂ layeredDigitSum system n (sStep t lam e om n) (L' v))
      rw [layeredDigitSum_smul system hPairAux tt (nondegenerate_of_pair_left hLLPrimeNondeg), layeredDigitSum_smul system hPairFinal tt (nondegenerate_of_pair_right hLLPrimeNondeg), smul_box]
  · intro N hN hcard L L' hF
    have key := hTotalDegLe N hN (fun _ => ()) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : blockMinGram p n (scaledShiftedProfile t om n + blockMinGram_split_bound t om) (sideLengthProfile e om) =
          blockMinGram p n (fun i μ => scaledShiftedProfile t om n i μ + blockMinGram_split_bound t om i μ) (sideLengthProfile e om) := rfl
      have e2 : ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (blockMinGram_split_bound t om m + LogIntegration.rho2 t))
            (ZeroEstimates.cut2 p (boundedXProfile t lam e om m - sideLengthProfile e om m)) =
          ∑ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (fun μ => blockMinGram_split_bound t om i μ + LogIntegration.rho2 t μ))
            (ZeroEstimates.cut2 p (fun μ => boundedXProfile t lam e om i μ - sideLengthProfile e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have hExpEqPow2 : ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (LogIntegration.rho2 t))
            (ZeroEstimates.cut2 p (boundedXProfile t lam e om m - sideLengthProfile e om m)) =
          ∑ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (LogIntegration.rho2 t))
            (ZeroEstimates.cut2 p (fun μ => boundedXProfile t lam e om i μ - sideLengthProfile e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have hSumSplit5 : ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, ((boundedXProfile t lam e om m μ : ℝ) - sideLengthProfile e om m μ) * μ ∂logMeasure p =
          ∑ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (fun μ => boundedXProfile t lam e om i μ - sideLengthProfile e om i μ))
            (ZeroEstimates.cut2 p identityProfile) :=
        Finset.sum_congr rfl fun m _ => (logInner_cutOut_sub_identity_eq_integral hw (hWindowComparison m)).symm
      have hTerm9 := LogIntegration.model_integral_pos (p := p) hw h
      have hR := sum_logInner_cutOut_le (p := p) (n := n) (f := fun _ => LogIntegration.rho2 t)
        (g := fun i μ => boundedXProfile t lam e om i μ - sideLengthProfile e om i μ) hTPos.le zero_le_one (fun _ μ _ => hRhoCastLeT μ) hb1
      have h6 := mul_le_mul_of_nonneg_left (hScaledThreshold _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.hLamEq7]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, hExpEqPow2, hSumSplit5]
      linarith
    · refine nondegenerate_of_mem fun v hWitness => ?_
      have hLLPrimeNondeg := nondegenerate_of_lift hE (hF v hWitness)
      simp only [ImportedGap.invFun_projective_embedding]
      have hA : scaledShiftedProfile t om n = tt • truncatedProfile om n := by
        funext i μ
        simp only [scaledShiftedProfile, truncatedProfile, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp [tt]
      show layeredDigitSum system n (scaledShiftedProfile t om n) (L v) ⊞₂ layeredDigitSum system n (blockMinGram_split_bound t om) (L' v) =
        tt • (layeredDigitSum system n (truncatedProfile om n) (L v) ⊞₂ layeredDigitSum system n om (L' v))
      rw [hA, show blockMinGram_split_bound t om = tt • om from rfl, layeredDigitSum_smul system hLimitAux tt (nondegenerate_of_pair_left hLLPrimeNondeg),
        layeredDigitSum_smul system hom tt (nondegenerate_of_pair_right hLLPrimeNondeg), smul_box]

end ZeroEstimates
