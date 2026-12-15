/- Reading edition
Defines three-branch profile triples and their target Gram values, proves logarithmic
inner product integrability and ratio bounds, and verifies exact branch Gram identities
with error-perturbed lower bounds.
-/

module
public import P.ZeroEstimates.I.InvariantFiltrationApproximation
public import P.ZeroEstimates.L.LogDistanceFromUniformIntervalError

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ThreeBranchProfileIdentities
open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def branchUpperProfile (n : ℕ) (σ lo hi : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • a
  | 1 => prefixProfile n fun _ => lo
  | 2 => prefixProfile n fun _ => hi

def branchLowerProfile (σ : ℝ≥0) (c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • c
  | 1 => 0
  | 2 => 0

def branchGapProfile (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • (a - c)
  | 1 => fun _ μ => min lo μ.toNNReal
  | 2 => fun _ μ => min hi μ.toNNReal

def branchTargetValue (p n : ℕ) [Fact p.Prime] (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℝ
  | 0 => σ * (blockMinGram p n a a + blockMinGram p n c c)
  | 1 => lo * ZeroEstimates.Cone.mass2 p n a
  | 2 => hi * ZeroEstimates.Cone.mass2 p n c + ∑ m ∈ Finset.range n, ∫ μ in admissibleWindow p, ((a m μ : ℝ) - c m μ) * μ ∂logMeasure p

theorem measurableSet_admissibleWindow : MeasurableSet (admissibleWindow p) := by
  unfold admissibleWindow
  exact measurableSet_Ioo

theorem integrable_mul_comp {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (hFBound13 : ∀ μ, f μ ≤ F) (hGBound11 : ∀ μ, g μ ≤ G) : Integrable (fun μ => (f μ : ℝ) * g μ) (logMeasure p) := by
  haveI := AuxiliaryTheory.CoordinateModels.ProjectionDecomposition.is_finite_measure_log_measure2 (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable ((F : ℝ) * G)
    (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast hFBound13 μ) (by exact_mod_cast hGBound11 μ) (by positivity) (by positivity)

theorem integrable_cutoff {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (hFBound13 : ∀ μ, f μ ≤ F) (hGBound11 : ∀ μ, g μ ≤ G) :
    Integrable (fun μ => (ZeroEstimates.cut2 p f μ : ℝ) * ZeroEstimates.cut2 p g μ) (logMeasure p) :=
  integrable_mul_comp (hf.indicator measurableSet_admissibleWindow) (hg.indicator measurableSet_admissibleWindow)
    (fun μ => (Set.indicator_le_self _ _ μ).trans (hFBound13 μ)) (fun μ => (Set.indicator_le_self _ _ μ).trans (hGBound11 μ))

theorem logInner_le_mul_log_ratio {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0} (hFBound13 : ∀ μ, f μ ≤ F)
    (hGBound11 : ∀ μ, g μ ≤ G) {K lo hi : ℝ} (hK : 0 ≤ K) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (h : ∀ μ, (f μ : ℝ) * g μ ≤ (Set.Icc lo hi).indicator (fun _ => K) μ) :
    logInner p f g ≤ K * Real.log (hi / lo) := by
  haveI := AuxiliaryTheory.CoordinateModels.ProjectionDecomposition.is_finite_measure_log_measure2 (p := p)
  unfold logInner
  have hint : Integrable (fun μ => (Set.Icc lo hi).indicator (fun _ => K) μ) (logMeasure p) :=
    (integrable_const K).indicator measurableSet_Icc
  calc ∫ μ, (f μ : ℝ) * g μ ∂logMeasure p ≤ ∫ μ, (Set.Icc lo hi).indicator (fun _ => K) μ ∂logMeasure p :=
        integral_mono (integrable_mul_comp hf hg hFBound13 hGBound11) hint fun μ => h μ
    _ = (logMeasure p).real (Set.Icc lo hi) * K := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ Real.log (hi / lo) * K := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg ((one_le_div hlo).2 hlh))
          (ZeroEstimates.ShavedTentBounds.logMeasure_Icc_le_log_ratio p hlo hlh)
    _ = K * Real.log (hi / lo) := mul_comm _ _

theorem log_ratio_le_one {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ 19 / 10 * lo) :
    Real.log (hi / lo) ≤ 1 := by
  have hpos : 0 < hi / lo := div_pos (hlo.trans_le hlh) hlo
  have h2 : hi / lo ≤ 2 := by
    rw [div_le_iff₀ hlo]
    linarith
  linarith [Real.log_le_sub_one_of_pos hpos]

theorem integrable_logMeasure_of_bound {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ μ, |f μ| ≤ C) : Integrable f (logMeasure p) := by
  haveI := AuxiliaryTheory.CoordinateModels.ProjectionDecomposition.is_finite_measure_log_measure2 (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun μ => by
    rw [Real.norm_eq_abs]; exact h μ)

theorem log_inner_le_of_short_support {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K)
    (hg1 : ∀ μ, g μ ≤ 1) {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hgs : ∀ μ, g μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) :
    logInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p g) ≤ K := by
  have hLoRealPos : (0 : ℝ) < lo := by have : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
                                       linarith
  have hLoLeHiReal : (lo : ℝ) ≤ hi := by exact_mod_cast hlh
  have hcf : ∀ μ, ZeroEstimates.cut2 p f μ ≤ K := fun μ => (Set.indicator_le_self _ _ μ).trans (hfK μ)
  have hcg : ∀ μ, ZeroEstimates.cut2 p g μ ≤ 1 := fun μ => (Set.indicator_le_self _ _ μ).trans (hg1 μ)
  have h := logInner_le_mul_log_ratio (p := p) (hf.indicator measurableSet_admissibleWindow) (hg.indicator measurableSet_admissibleWindow) hcf hcg
    (K := K) K.2 hLoRealPos hLoLeHiReal (fun μ => by
      show (ZeroEstimates.cut2 p f μ : ℝ) * ZeroEstimates.cut2 p g μ ≤ _
      by_cases h0 : g μ = 0
      · have : ZeroEstimates.cut2 p g μ = 0 := by
          unfold ZeroEstimates.cut2
          by_cases hμ : μ ∈ admissibleWindow p
          · rw [Set.indicator_of_mem hμ, h0]
          · rw [Set.indicator_of_notMem hμ]
        rw [this, NNReal.coe_zero, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => K.2) μ
      · rw [Set.indicator_of_mem (show μ ∈ Set.Icc (lo : ℝ) hi from hgs μ h0)]
        have e1 : (ZeroEstimates.cut2 p f μ : ℝ) ≤ K := by exact_mod_cast hcf μ
        have e2 : (ZeroEstimates.cut2 p g μ : ℝ) ≤ 1 := by exact_mod_cast hcg μ
        calc (ZeroEstimates.cut2 p f μ : ℝ) * ZeroEstimates.cut2 p g μ ≤ K * 1 :=
              mul_le_mul e1 e2 (by positivity) K.2
          _ = K := mul_one _)
  have hl := log_ratio_le_one hLoRealPos hLoLeHiReal hhi
  calc logInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p g) ≤ K * Real.log (hi / lo) := h
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left hl K.2
    _ = K := mul_one _

section Pair

variable (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hac : ∀ m, ∀ μ ∈ admissibleWindow p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)

include ha hc hac in
theorem logInner_branchZero_eq (σ : ℝ≥0) (m : ℕ) :
    logInner p (ZeroEstimates.cut2 p ((σ • a + σ • c) m)) (ZeroEstimates.cut2 p (c m)) +
            logInner p (ZeroEstimates.cut2 p ((σ • c) m + (σ • (a - c)) m)) (ZeroEstimates.cut2 p (a m - c m)) =
      σ * (logInner p (ZeroEstimates.cut2 p (a m)) (ZeroEstimates.cut2 p (a m)) + logInner p (ZeroEstimates.cut2 p (c m)) (ZeroEstimates.cut2 p (c m))) := by
  obtain ⟨firstWeight, hNondegenerate12⟩ := ha.2.1
  obtain ⟨GaloisTransferData, hBc⟩ := hc.2.1
  have hMemLower := ha.1 m
  have hcAtM := hc.1 m
  have hScaledSumBound : ∀ μ, (σ • a + σ • c) m μ ≤ σ * firstWeight + σ * GaloisTransferData := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (hNondegenerate12 m μ) zero_le) (mul_le_mul_of_nonneg_left (hBc m μ) zero_le)
  have hScaledDiffSumBound : ∀ μ, ((σ • c) m + (σ • (a - c)) m) μ ≤ σ * GaloisTransferData + σ * firstWeight := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (hBc m μ) zero_le) (mul_le_mul_of_nonneg_left (tsub_le_self.trans (hNondegenerate12 m μ)) zero_le)
  have one_le_I_two : Integrable (fun μ => (ZeroEstimates.cut2 p ((σ • a + σ • c) m) μ : ℝ) * ZeroEstimates.cut2 p (c m) μ) (logMeasure p) :=
    integrable_cutoff (p := p) ((hMemLower.const_smul σ).add (hcAtM.const_smul σ)) hcAtM hScaledSumBound (hBc m)
  have alpha_add_three_le_two_pow_I_two : Integrable (fun μ => (ZeroEstimates.cut2 p ((σ • c) m + (σ • (a - c)) m) μ : ℝ) * ZeroEstimates.cut2 p (a m - c m) μ)
      (logMeasure p) :=
    integrable_cutoff (p := p) ((hcAtM.const_smul σ).add ((hMemLower.sub hcAtM).const_smul σ)) (hMemLower.sub hcAtM) hScaledDiffSumBound
    (fun μ => tsub_le_self.trans (hNondegenerate12 m μ))
  have hIntA := integrable_cutoff (p := p) hMemLower hMemLower (hNondegenerate12 m) (hNondegenerate12 m)
  have hIntIndicator2 := integrable_cutoff (p := p) hcAtM hcAtM (hBc m) (hBc m)
  unfold logInner
  rw [← integral_add one_le_I_two alpha_add_three_le_two_pow_I_two, ← integral_add hIntA hIntIndicator2, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ admissibleWindow p
  · have hca := (hac m μ hμ).1
    simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hca]
    ring
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem logInner_branchOne_eq {lo : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ) (m : ℕ) :
    logInner p (ZeroEstimates.cut2 p (fun _ => lo)) (ZeroEstimates.cut2 p (c m)) +
            logInner p (ZeroEstimates.cut2 p (fun μ : ℝ => min lo μ.toNNReal)) (ZeroEstimates.cut2 p (a m - c m)) =
      lo * logIntegral p (ZeroEstimates.cut2 p (a m)) := by
  obtain ⟨firstWeight, hNondegenerate12⟩ := ha.2.1
  obtain ⟨GaloisTransferData, hBc⟩ := hc.2.1
  have hMemLower := ha.1 m
  have hcAtM := hc.1 m
  have one_le_I_two := integrable_cutoff (p := p) (measurable_const (a := lo)) hcAtM (fun _ => le_rfl) (hBc m)
  have alpha_add_three_le_two_pow_I_two := integrable_cutoff (p := p) (measurable_const.min measurable_real_toNNReal) (hMemLower.sub hcAtM)
    (fun μ => min_le_left lo μ.toNNReal) (fun μ => tsub_le_self.trans (hNondegenerate12 m μ))
  unfold logInner logIntegral
  rw [← integral_add one_le_I_two alpha_add_three_le_two_pow_I_two, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ admissibleWindow p
  · have hca := (hac m μ hμ).1
    simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := le_trans lo.2 h1
      have hBelowFind : min lo μ.toNNReal = lo := min_eq_left ((Real.le_toNNReal_iff_coe_le hμ0).2 h1)
      rw [hBelowFind, NNReal.coe_sub hca]
      ring
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem logInner_branchTwo_eq {hi : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → μ ≤ hi) (m : ℕ) :
    logInner p (ZeroEstimates.cut2 p (fun _ => hi)) (ZeroEstimates.cut2 p (c m)) +
            logInner p (ZeroEstimates.cut2 p (fun μ : ℝ => min hi μ.toNNReal)) (ZeroEstimates.cut2 p (a m - c m)) =
      hi * logIntegral p (ZeroEstimates.cut2 p (c m)) + ∫ μ in admissibleWindow p, ((a m μ : ℝ) - c m μ) * μ ∂logMeasure p := by
  obtain ⟨firstWeight, hNondegenerate12⟩ := ha.2.1
  obtain ⟨GaloisTransferData, hBc⟩ := hc.2.1
  have hMemLower := ha.1 m
  have hcAtM := hc.1 m
  have one_le_I_two := integrable_cutoff (p := p) (measurable_const (a := hi)) hcAtM (fun _ => le_rfl) (hBc m)
  have alpha_add_three_le_two_pow_I_two := integrable_cutoff (p := p) (measurable_const.min measurable_real_toNNReal) (hMemLower.sub hcAtM)
    (fun μ => min_le_left hi μ.toNNReal) (fun μ => tsub_le_self.trans (hNondegenerate12 m μ))
  have hIntA : Integrable (fun μ => (hi : ℝ) * ZeroEstimates.cut2 p (c m) μ) (logMeasure p) :=
    (integrable_logMeasure_of_bound (hcAtM.indicator measurableSet_admissibleWindow).coe_nnreal_real GaloisTransferData fun μ => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast (Set.indicator_le_self _ _ μ).trans (hBc m μ)).const_mul _
  have hIntIndicator2 : Integrable ((admissibleWindow p).indicator fun μ => ((a m μ : ℝ) - c m μ) * μ) (logMeasure p) := by
    refine integrable_logMeasure_of_bound ((((hMemLower.coe_nnreal_real).sub hcAtM.coe_nnreal_real).mul measurable_id).indicator
      measurableSet_admissibleWindow) ((firstWeight + GaloisTransferData) * p) fun μ => ?_
    by_cases hμ : μ ∈ admissibleWindow p
    · rw [Set.indicator_of_mem hμ, abs_mul]
      have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold admissibleWindow at h
        exact h
      have e1 : |(a m μ : ℝ) - c m μ| ≤ firstWeight + GaloisTransferData := by
        rw [abs_le]
        have := hNondegenerate12 m μ
        have := hBc m μ
        constructor <;> push_cast <;> nlinarith [NNReal.coe_nonneg (a m μ), NNReal.coe_nonneg (c m μ),
          (show (a m μ : ℝ) ≤ firstWeight by exact_mod_cast hNondegenerate12 m μ), (show (c m μ : ℝ) ≤ GaloisTransferData by exact_mod_cast hBc m μ)]
      have e2 : |μ| ≤ p := by
        rw [abs_of_pos (by linarith [hμ'.1])]
        linarith [hμ'.2]
      exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  rw [← integral_indicator measurableSet_admissibleWindow]
  unfold logInner logIntegral
  rw [← integral_add one_le_I_two alpha_add_three_le_two_pow_I_two, ← integral_const_mul, ← integral_add hIntA hIntIndicator2]
  congr 1
  funext μ
  by_cases hμ : μ ∈ admissibleWindow p
  · have hca := (hac m μ hμ).1
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold admissibleWindow at h
        exact h
    simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
      have hBelowFind : min hi μ.toNNReal = μ.toNNReal := min_eq_right ((Real.toNNReal_le_iff_le_coe).2 h1)
      rw [hBelowFind, NNReal.coe_sub hca, Real.coe_toNNReal _ hμ0]
      ring
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

end Pair

section Clause

variable (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hac : ∀ m, ∀ μ ∈ admissibleWindow p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
  (hOneLeA3 : ∀ m μ, a m μ ≤ 1) {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
  (hhi : (hi : ℝ) ≤ 19 / 10 * lo) (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)

include ha hc hOneLeA3 hlo hlh hhi hsupp in
theorem log_inner_cutoff_sub_le {f : ℝ → ℝ≥0} (hf : Measurable f) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K) (m : ℕ) :
    logInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p (a m - c m)) ≤ K :=
  log_inner_le_of_short_support (p := p) hf ((ha.1 m).sub (hc.1 m)) hfK (fun μ => tsub_le_self.trans (hOneLeA3 m μ)) hlo hlh hhi
    (fun μ h => hsupp m μ fun h0 => h (by show a m μ - c m μ = 0; rw [h0, zero_tsub]))

include ha hc hOneLeA3 hlo hlh hhi hsupp in
theorem blockMinGram_sub_self_le : blockMinGram p n (a - c) (a - c) ≤ n := by
  unfold blockMinGram
  calc ∑ i ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p ((a - c) i)) (ZeroEstimates.cut2 p ((a - c) i))
        ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h := log_inner_cutoff_sub_le (p := p) ha hc hOneLeA3 hlo hlh hhi hsupp ((ha.1 i).sub (hc.1 i)) (K := 1)
            (fun μ => tsub_le_self.trans (hOneLeA3 i μ)) i
          rw [NNReal.coe_one] at h
          exact h
    _ = n := by simp

include ha hc in
theorem measurable_branchGapProfile (j : Fin 3) (m : ℕ) : Measurable (branchGapProfile σ lo hi a c j m) := by
  fin_cases j
  · exact ((ha.1 m).sub (hc.1 m)).const_smul σ
  · exact measurable_const.min measurable_real_toNNReal
  · exact measurable_const.min measurable_real_toNNReal

include hOneLeA3 hσ hlh in
theorem profile_component_le_hi (j : Fin 3) (m : ℕ) (μ : ℝ) : branchGapProfile σ lo hi a c j m μ ≤ hi := by
  fin_cases j
  · show σ * (a m μ - c m μ) ≤ hi
    exact (mul_le_of_le_one_right zero_le (tsub_le_self.trans (hOneLeA3 m μ))).trans (hσ.trans hlh)
  · exact (min_le_left _ _).trans hlh
  · exact min_le_left _ _

include ha hc hOneLeA3 hσ hlo hlh hhi hsupp in
theorem sum_logInner_branchGap_le (j : Fin 3) :
    ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (branchGapProfile σ lo hi a c j m)) (ZeroEstimates.cut2 p (a m - c m)) ≤ n * hi := by
  calc ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (branchGapProfile σ lo hi a c j m)) (ZeroEstimates.cut2 p (a m - c m))
        ≤ ∑ _m ∈ Finset.range n, (hi : ℝ) := Finset.sum_le_sum fun m _ =>
          log_inner_cutoff_sub_le (p := p) ha hc hOneLeA3 hlo hlh hhi hsupp (measurable_branchGapProfile ha hc j m) (profile_component_le_hi hOneLeA3 hσ hlh j m) m
    _ = n * hi := by simp

include ha hc hac hsupp in
theorem branchGram_sum_eq_target (j : Fin 3) :
    blockMinGram p n (branchUpperProfile n σ lo hi a j + branchLowerProfile σ c j) c +
        ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (branchLowerProfile σ c j m + branchGapProfile σ lo hi a c j m)) (ZeroEstimates.cut2 p (a m - c m)) =
      branchTargetValue p n σ lo hi a c j := by
  fin_cases j
  · show blockMinGram p n (σ • a + σ • c) c +
        ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p ((σ • c) m + (σ • (a - c)) m)) (ZeroEstimates.cut2 p (a m - c m)) =
      σ * (blockMinGram p n a a + blockMinGram p n c c)
    unfold blockMinGram
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => logInner_branchZero_eq ha hc hac σ m
  · show blockMinGram p n (prefixProfile n (fun _ => lo) + 0) c +
        ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m))
          (ZeroEstimates.cut2 p (a m - c m)) = lo * ZeroEstimates.Cone.mass2 p n a
    unfold blockMinGram ZeroEstimates.Cone.mass2
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (prefixProfile n (fun _ => lo) + 0) m = fun _ => lo := by
      funext μ
      simp [prefixProfile, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m = fun μ : ℝ => min lo μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact logInner_branchOne_eq ha hc hac (fun m μ h => (hsupp m μ h).1) m
  · show blockMinGram p n (prefixProfile n (fun _ => hi) + 0) c +
        ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m))
          (ZeroEstimates.cut2 p (a m - c m)) =
      hi * ZeroEstimates.Cone.mass2 p n c + ∑ m ∈ Finset.range n, ∫ μ in admissibleWindow p, ((a m μ : ℝ) - c m μ) * μ ∂logMeasure p
    unfold blockMinGram ZeroEstimates.Cone.mass2
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (prefixProfile n (fun _ => hi) + 0) m = fun _ => hi := by
      funext μ
      simp [prefixProfile, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m = fun μ : ℝ => min hi μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact logInner_branchTwo_eq ha hc hac (fun m μ h => (hsupp m μ h).2) m

include ha hc hac hOneLeA3 hσ hlo hlh hhi hsupp in
theorem branchTarget_sub_error_le (j : Fin 3) {ε : ℝ} (hε : 0 ≤ ε) :
    branchTargetValue p n σ lo hi a c j - ε * (n * hi) ≤
      blockMinGram p n (branchUpperProfile n σ lo hi a j + branchLowerProfile σ c j) c +
        ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (branchLowerProfile σ c j m + branchGapProfile σ lo hi a c j m)) (ZeroEstimates.cut2 p (a m - c m)) -
        ε * ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (branchGapProfile σ lo hi a c j m)) (ZeroEstimates.cut2 p (a m - c m)) := by
  rw [branchGram_sum_eq_target ha hc hac hsupp j]
  linarith [mul_le_mul_of_nonneg_left (sum_logInner_branchGap_le ha hc hOneLeA3 hσ hlo hlh hhi hsupp (p := p) j) hε]

end Clause

end ZetaTheory.IsAdmissibleZeta.ThreeBranchProfileIdentities
