/- Reading edition
Lifts real stage formulas to nonnegative measurable sequences and proves monotonicity,
eventual vanishing, pointwise identities, and a common upper bound of S + n + 2.
-/

module
public import P.ZeroEstimates.W.WindowWeightsAndTwoSlotForms
public import P.ZeroEstimates.T.ThresholdProfileConstruction
public import P.ZeroEstimates.T.ThresholdDecayAndAverageIdentities
public import P.ZeroEstimates.A.AdjustedProfileInterlacingAndGap
public import P.ZeroEstimates.B.BranchConfigurationsAndEnergyInputs
public import P.ZeroEstimates.B.BarrierSequenceTailAndBounds
public import P.ZeroEstimates.M.MeasurabilityOfBarrierSequences

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.WeightParameters
open ExceptionRate ZeroEstimates.BarrierStageProfiles

def complementWeight (t μ : ℝ) : ℝ := clippedRamp t μ

def lamShift (lam μ : ℝ) : ℝ := positivePartSlope lam μ

def realProfile (om : ℕ → ℝ → ℝ≥0) (μ : ℝ) : ℕ → ℝ := fun j => (om j μ : ℝ)

def intStep (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if 0 < μ then (f e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) i).toNNReal else 0

def pS (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  intStep (fun e al lamShift ω => ExceptionRate.p e al lamShift ω n) t lam e om

def qStep (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  intStep (fun e al lamShift ω => ExceptionRate.q e al lamShift ω n) t lam e om

def rStep (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  intStep (fun e al lamShift ω => ExceptionRate.upperExcess e al lamShift ω n) t lam e om

def sStep (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  intStep (fun e al lamShift ω => ExceptionRate.lowerExcess e al lamShift ω n) t lam e om

def shiftedHalfA (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  intStep (fun e al lamShift ω i => if i < n then ExceptionRate.upperProfile2 e al lamShift ω n i - 1 / 2 else 0) t lam e om

def shiftedHalfB (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  intStep (fun e al lamShift ω i => if i < n then ExceptionRate.lowerProfile e al lamShift ω n i - 1 / 2 else 0) t lam e om

def upperStageProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  intStep (fun e al lamShift ω i => if i ≤ n then ExceptionRate.a' e al lamShift ω n i else 0) t lam e om

def lowerStageProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  intStep (fun e al lamShift ω i => if i < n then ExceptionRate.c' e al lamShift ω n i else 0) t lam e om

structure ProfileHypotheses (t lam e S : ℝ) (k i₀ n : ℕ) (om : ℕ → ℝ → ℝ≥0) : Prop where
  t_pos : 0 < t
  k_pos : 1 ≤ k
  logBalancedWordCount_eq_sum : lam = k * t
  tPowInvPos : 0 < e
  power_bound : e ≤ 1 / 4
  hNBound5 : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n
  toBoundedStep : IsDecreasingProfile i₀ om
  omega_le : ∀ i μ, (om i μ : ℝ) ≤ S
  hOmegaStep : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (signedRampDifference t lam μ) 0

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private lemma measurable_inputs (h : ProfileHypotheses t lam e S k i₀ n om) :
    (Measurable fun μ => complementWeight t μ) ∧ (Measurable fun μ => lamShift lam μ) ∧
      ∀ i, Measurable fun μ => realProfile om μ i :=
  ⟨measurable_const.min ((measurable_id'.max measurable_const).div_const t),
    (measurable_id'.max measurable_const).div_const lam, fun i => (h.toBoundedStep.1 i).coe_nnreal_real⟩

private lemma decreasing_profile_of_bounds (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (N : ℕ)
    (B : ℝ) (hm : ∀ i, Measurable fun μ => f e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) i)
    (hB : ∀ i μ, 0 < μ → f e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) i ≤ B)
    (hmono : ∀ i μ, 0 < μ → f e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) (i + 1) ≤
      max (f e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) i) 0)
    (hz : ∀ i μ, 0 < μ → N ≤ i → f e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) i ≤ 0) :
    IsDecreasingProfile N (intStep f t lam e om) := by
  refine ⟨fun i => ?_, ⟨B.toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (hm i).real_toNNReal
      measurable_const
  · unfold intStep
    split_ifs with hμ
    · exact Real.toNNReal_le_toNNReal (hB i μ hμ)
    · exact bot_le
  · unfold intStep
    split_ifs with hμ
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal', Real.coe_toNNReal']
      exact max_le (hmono i μ hμ) (le_max_right _ _)
    · exact le_rfl
  · funext μ
    simp only [intStep, Pi.zero_apply]
    split_ifs with hμ
    · exact Real.toNNReal_of_nonpos (hz i μ hμ hi)
    · rfl

private lemma int_step_coe_eq_max (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) {μ : ℝ}
    (hμ : 0 < μ) : (intStep f t lam e om i μ : ℝ) = max (f e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) i) 0 := by
  simp only [intStep, if_pos hμ, Real.coe_toNNReal']

private lemma bound_of_pos (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ B : ℝ)
    (hB0 : 0 ≤ B) (hB : 0 < μ → f e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) i ≤ B) :
    (intStep f t lam e om i μ : ℝ) ≤ B := by
  unfold intStep
  split_ifs with hμ
  · rw [Real.coe_toNNReal']
    exact max_le (hB hμ) hB0
  · simpa using hB0

private lemma lam_pos3 (h : ProfileHypotheses t lam e S k i₀ n om) : 0 < lam := by
  have ht := h.t_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  rw [h.logBalancedWordCount_eq_sum]
  nlinarith

private lemma slope_le_one (h : ProfileHypotheses t lam e S k i₀ n om) (μ : ℝ) : signedRampDifference t lam μ ≤ 1 := by
  have h1 : clippedRamp t μ ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ positivePartSlope lam μ := div_nonneg (le_max_right _ _) (lam_pos3 h).le
  unfold signedRampDifference
  linarith

theorem profile_hypothesis_holds (h : ProfileHypotheses t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    ExceptionRate.satisfiesStageHypotheses e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n i₀ := by
  have ht := h.t_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have hLamPos : 0 < lam := by rw [h.logBalancedWordCount_eq_sum]; nlinarith
  refine ⟨h.tPowInvPos, h.power_bound, ?_, min_le_left _ _, ?_, fun i => (om i μ).2, ?_, fun i hi => ?_,
    fun i => h.hOmegaStep i μ, h.hNBound5⟩
  · exact le_min zero_le_one (div_nonneg (le_max_right _ _) ht.le)
  · exact div_pos (lt_max_of_lt_left hμ) hLamPos
  · exact antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.toBoundedStep.2.2.1 i μ)
  · simp [realProfile, h.toBoundedStep.2.2.2 i hi]

theorem int_step_coe_eqs (h : ProfileHypotheses t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (pS t lam e om n i μ : ℝ) = ExceptionRate.p e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n i ∧
    (qStep t lam e om n i μ : ℝ) = ExceptionRate.q e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n i ∧
    (i < n → (rStep t lam e om n i μ : ℝ) = ExceptionRate.upperExcess e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n i ∧
      (sStep t lam e om n i μ : ℝ) = ExceptionRate.lowerExcess e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n i ∧
      (shiftedHalfA t lam e om n i μ : ℝ) = ExceptionRate.upperProfile2 e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n i - 1 / 2 ∧
      (shiftedHalfB t lam e om n i μ : ℝ) = ExceptionRate.lowerProfile e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n i - 1 / 2 ∧
      (lowerStageProfile t lam e om n i μ : ℝ) = ExceptionRate.c' e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n i) ∧
    (i ≤ n → (upperStageProfile t lam e om n i μ : ℝ) = ExceptionRate.a' e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) n i) := by
  have H := profile_hypothesis_holds h hμ
  obtain ⟨hFirstProp, hqp, -, -⟩ := ExceptionRate.cumulative_bounds_and_interlacing H i
  have hw := H.nonneg5 i
  simp only [pS, qStep, rStep, sStep, shiftedHalfA, shiftedHalfB, lowerStageProfile, upperStageProfile, int_step_coe_eq_max _ _ _ _ _ _ hμ]
  refine ⟨max_eq_left (by linarith), max_eq_left hFirstProp, fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨hX, hY, -, -⟩ := ExceptionRate.profile_half_bounds_and_interlacing H i hi
    obtain ⟨witness, hWitnessSpec⟩ := ExceptionRate.profile_pos_parts_eq_excesses H i hi
    simp only [if_pos hi]
    refine ⟨max_eq_left ?_, max_eq_left ?_, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left ?_⟩
    · rw [← witness]
      exact le_max_right _ _
    · rw [← hWitnessSpec]
      exact le_max_right _ _
    · unfold ExceptionRate.c'
      linarith
  · simp only [if_pos hi]
    refine max_eq_left ?_
    unfold ExceptionRate.a'
    linarith

theorem first_profiles_decreasing (h : ProfileHypotheses t lam e S k i₀ n om) :
    IsDecreasingProfile n (pS t lam e om n) ∧ IsDecreasingProfile n (qStep t lam e om n) ∧ IsDecreasingProfile n (rStep t lam e om n) ∧
      IsDecreasingProfile n (sStep t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := measurable_inputs h
  have hS : ∀ μ i, realProfile om μ i ≤ S := fun μ i => h.omega_le i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine decreasing_profile_of_bounds (fun e al lamShift ω => ExceptionRate.p e al lamShift ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_p hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (p_succ_le (profile_hypothesis_holds h hμ) i))
      (fun i μ hμ hi => (p_eq_zero (profile_hypothesis_holds h hμ) hi).le)
    exact (ExceptionRate.cumulative_bounds_and_interlacing (profile_hypothesis_holds h hμ) i).2.2.1.trans (stage_le_bound2 (profile_hypothesis_holds h hμ) (hS μ))
  · refine decreasing_profile_of_bounds (fun e al lamShift ω => ExceptionRate.q e al lamShift ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_q hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (q_succ_le (profile_hypothesis_holds h hμ) i))
      (fun i μ hμ hi => (q_eq_zero (profile_hypothesis_holds h hμ) hi).le)
    exact ((ExceptionRate.cumulative_bounds_and_interlacing (profile_hypothesis_holds h hμ) i).2.1.trans (ExceptionRate.cumulative_bounds_and_interlacing (profile_hypothesis_holds h hμ) i).2.2.1).trans
      (stage_le_bound2 (profile_hypothesis_holds h hμ) (hS μ))
  · exact decreasing_profile_of_bounds (fun e al lamShift ω => ExceptionRate.upperExcess e al lamShift ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_ratio hA hP hW i) (fun i μ hμ => upperExcess_le_bound (profile_hypothesis_holds h hμ) (hS μ) i)
      (fun i μ hμ => upperExcess_succ_le_max (profile_hypothesis_holds h hμ) i) (fun i μ hμ hi => (upperExcess_eq_zero (profile_hypothesis_holds h hμ) hi).le)
  · exact decreasing_profile_of_bounds (fun e al lamShift ω => ExceptionRate.lowerExcess e al lamShift ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_drift hA hP hW i) (fun i μ hμ => lowerExcess_le_bound (profile_hypothesis_holds h hμ) (hS μ) i)
      (fun i μ hμ => lowerExcess_succ_le_max (profile_hypothesis_holds h hμ) i) (fun i μ hμ hi => (lowerExcess_eq_zero (profile_hypothesis_holds h hμ) hi).le)

theorem second_profiles_decreasing (h : ProfileHypotheses t lam e S k i₀ n om) :
    IsDecreasingProfile n (shiftedHalfA t lam e om n) ∧ IsDecreasingProfile n (shiftedHalfB t lam e om n) ∧ IsDecreasingProfile n (lowerStageProfile t lam e om n) ∧
      IsDecreasingProfile (n + 1) (upperStageProfile t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := measurable_inputs h
  have hS : ∀ μ i, realProfile om μ i ≤ S := fun μ i => h.omega_le i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine decreasing_profile_of_bounds (fun e al lamShift ω i => if i < n then ExceptionRate.upperProfile2 e al lamShift ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((measurable_slack hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => shifted_upperProfile_le_bound (profile_hypothesis_holds h hμ) (hS μ) i) (fun i μ hμ => shifted_upperProfile_succ_le (profile_hypothesis_holds h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine decreasing_profile_of_bounds (fun e al lamShift ω i => if i < n then ExceptionRate.lowerProfile e al lamShift ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((measurable_gap hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => shifted_lowerProfile_le_bound (profile_hypothesis_holds h hμ) (hS μ) i) (fun i μ hμ => shifted_lowerProfile_succ_le (profile_hypothesis_holds h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine decreasing_profile_of_bounds (fun e al lamShift ω i => if i < n then ExceptionRate.c' e al lamShift ω n i else 0) t lam e om n
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (measurable_cPrime hA hP hW i) measurable_const)
      (fun i μ hμ => cPrime_le_add (profile_hypothesis_holds h hμ) (hS μ) i) (fun i μ hμ => cPrime_succ_le_max (profile_hypothesis_holds h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine decreasing_profile_of_bounds (fun e al lamShift ω i => if i ≤ n then ExceptionRate.a' e al lamShift ω n i else 0) t lam e om (n + 1)
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (measurable_aPrime hA hP hW i) measurable_const)
      (fun i μ hμ => aPrime_le_add (profile_hypothesis_holds h hμ) (hS μ) i) (fun i μ hμ => truncated_aPrime_succ_le (profile_hypothesis_holds h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i ≤ n by omega), le_refl]

theorem aux_profiles_decreasing (h : ProfileHypotheses t lam e S k i₀ n om) :
    IsDecreasingProfile n (ZeroEstimates.upperThreshold2 (signedRampDifference t lam) e om) ∧ IsDecreasingProfile n (ZeroEstimates.lowerThreshold2 e om) := by
  obtain ⟨hA, hP, hW⟩ := measurable_inputs h
  have he := h.tPowInvPos
  have hn : i₀ + 3 ≤ n := start_index_le_depth (profile_hypothesis_holds h one_pos)
  have hanti : ∀ μ, Antitone (realProfile om μ) := fun μ =>
    antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.toBoundedStep.2.2.1 i μ)
  have hz : ∀ μ i, i₀ ≤ i → realProfile om μ i = 0 := fun μ i hi => by simp [realProfile, h.toBoundedStep.2.2.2 i hi]
  have hS : ∀ μ i, realProfile om μ i ≤ S := fun μ i => h.omega_le i μ
  refine ⟨⟨fun i => (measurable_weight hA hP hW i).real_toNNReal, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi => ?_⟩, ⟨fun i => ?_, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩⟩
  · exact Real.toNNReal_le_toNNReal (upperThreshold_le _ (slope_le_one h μ) he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (upperThreshold_succ_le _ (hanti μ) i)
  · funext μ
    simp only [ZeroEstimates.upperThreshold2, Pi.zero_apply]
    rw [upperThreshold_eq_zero (w := fun j => (om j μ : ℝ)) _ he (hz μ) hn hi, Real.toNNReal_zero]
  · unfold ZeroEstimates.lowerThreshold2 ThresholdIteration.lowerThreshold2
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const |>.real_toNNReal
  · exact Real.toNNReal_le_toNNReal (lowerThreshold_le he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (lowerThreshold_succ_le (hanti μ) i)
  · funext μ
    simp only [ZeroEstimates.lowerThreshold2, Pi.zero_apply]
    rw [lowerThreshold_eq_zero (w := fun j => (om j μ : ℝ)) he (hz μ) hn hi, Real.toNNReal_zero]

theorem aux_profiles_coe_eq (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) :
    (ZeroEstimates.upperThreshold2 (signedRampDifference t lam) e om i μ : ℝ) = ExceptionRate.scaledThreshold e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) i ∧
      (ZeroEstimates.lowerThreshold2 e om i μ : ℝ) = ExceptionRate.sideLength3 e (realProfile om μ) i := by
  exact ⟨Real.coe_toNNReal _ (le_max_right _ _), Real.coe_toNNReal _ (le_max_right _ _)⟩

theorem profiles_le_add (h : ProfileHypotheses t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (qStep t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (rStep t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (sStep t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (shiftedHalfA t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (shiftedHalfB t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (upperStageProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (lowerStageProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (ZeroEstimates.upperThreshold2 (signedRampDifference t lam) e om i μ : ℝ) ≤ S + n + 2 ∧ (ZeroEstimates.lowerThreshold2 e om i μ : ℝ) ≤ S + n + 2 := by
  have hS : ∀ i, realProfile om μ i ≤ S := fun i => h.omega_le i μ
  have hw0 : 0 ≤ realProfile om μ 0 := (om 0 μ).2
  have hS0 : 0 ≤ S := hw0.trans (hS 0)
  have hB0 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have hLeShift : ∀ x : ℝ, x ≤ S + 1 + n → x ≤ S + n + 2 := fun x hx => by linarith
  refine ⟨bound_of_pos (fun e al lamShift ω => ExceptionRate.p e al lamShift ω n) t lam e om i μ _ hB0 fun hμ => hLeShift _
      ((ExceptionRate.cumulative_bounds_and_interlacing (profile_hypothesis_holds h hμ) i).2.2.1.trans (stage_le_bound2 (profile_hypothesis_holds h hμ) hS)),
    bound_of_pos (fun e al lamShift ω => ExceptionRate.q e al lamShift ω n) t lam e om i μ _ hB0 fun hμ => hLeShift _
      (((ExceptionRate.cumulative_bounds_and_interlacing (profile_hypothesis_holds h hμ) i).2.1.trans (ExceptionRate.cumulative_bounds_and_interlacing (profile_hypothesis_holds h hμ) i).2.2.1).trans
        (stage_le_bound2 (profile_hypothesis_holds h hμ) hS)),
    bound_of_pos (fun e al lamShift ω => ExceptionRate.upperExcess e al lamShift ω n) t lam e om i μ _ hB0 fun hμ => hLeShift _
      (upperExcess_le_bound (profile_hypothesis_holds h hμ) hS i),
    bound_of_pos (fun e al lamShift ω => ExceptionRate.lowerExcess e al lamShift ω n) t lam e om i μ _ hB0 fun hμ => hLeShift _
      (lowerExcess_le_bound (profile_hypothesis_holds h hμ) hS i),
    bound_of_pos (fun e al lamShift ω i => if i < n then ExceptionRate.upperProfile2 e al lamShift ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => hLeShift _ (shifted_upperProfile_le_bound (profile_hypothesis_holds h hμ) hS i),
    bound_of_pos (fun e al lamShift ω i => if i < n then ExceptionRate.lowerProfile e al lamShift ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => hLeShift _ (shifted_lowerProfile_le_bound (profile_hypothesis_holds h hμ) hS i),
    bound_of_pos (fun e al lamShift ω i => if i ≤ n then ExceptionRate.a' e al lamShift ω n i else 0) t lam e om i μ _ hB0
      fun hμ => hLeShift _ (aPrime_le_add (profile_hypothesis_holds h hμ) hS i),
    bound_of_pos (fun e al lamShift ω i => if i < n then ExceptionRate.c' e al lamShift ω n i else 0) t lam e om i μ _ hB0
      fun hμ => hLeShift _ (cPrime_le_add (profile_hypothesis_holds h hμ) hS i), ?_, ?_⟩
  · rw [(aux_profiles_coe_eq t lam e om i μ).1]
    have h1 : ExceptionRate.scaledThreshold e (complementWeight t μ) (lamShift lam μ) (realProfile om μ) i ≤ S + 1 :=
      upperThreshold_le _ (slope_le_one h μ) h.tPowInvPos hS hw0 i
    linarith
  · rw [(aux_profiles_coe_eq t lam e om i μ).2]
    have h1 : ExceptionRate.sideLength3 e (realProfile om μ) i ≤ S + 1 := lowerThreshold_le h.tPowInvPos hS hw0 i
    linarith

end ZeroEstimates.WeightParameters
