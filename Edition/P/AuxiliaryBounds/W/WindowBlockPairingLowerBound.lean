/- Reading edition
Combines infimum bounds, logarithmic integrability and narrow interval estimates to bound
a local pairing below with explicit window width and cardinality corrections.
-/

module
public import P.AuxiliaryBounds.W.WindowPairingLowerBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowPartition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem coe_iInf_le_of_forall_le {U : Set ℝ} {f : ℝ → ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (h : ∀ μ ∈ U, (f μ : ℝ) ≤ t) :
    ((⨅ μ : U, f μ : ℝ≥0) : ℝ) ≤ t := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨μ, hμ⟩⟩
  · rw [NNReal.iInf_empty]
    simpa using ht
  · exact (NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U))).trans (h μ hμ)

omit [Fact p.Prime] in
theorem iInf_le_of_mem {U : Set ℝ} {f : ℝ → ℝ≥0} {μ : ℝ} (hμ : μ ∈ U) : (⨅ μ : U, f μ : ℝ≥0) ≤ f μ :=
  ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U)

theorem is_finite_measure_log_measure : IsFiniteMeasure (logMeasure p) := by
  constructor
  unfold logMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]

theorem integrable_of_bounded {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ μ, |f μ| ≤ B) :
    Integrable f (logMeasure p) :=
  haveI := is_finite_measure_log_measure (p := p)
  (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => by rw [Real.norm_eq_abs]; exact hB μ)

theorem scaled_logInner_self_bounds {U : Set ℝ} (hU : MeasurableSet U) {lo δ' : ℝ} (hlo : 0 < lo) (hDeltaNonneg10 : 0 ≤ δ')
    (hUSubsetIcc : U ⊆ Set.Icc lo ((1 + δ') * lo)) {r : ℝ} (hr : 0 ≤ r) :
    r * weightMass p (indicatorWeight U) * (1 - δ') ≤ r / ((1 + δ') * lo) * weightInner p (indicatorWeight U) (indicatorWeight U) ∧
      r / ((1 + δ') * lo) * weightInner p (indicatorWeight U) (indicatorWeight U) ≤ r * weightMass p (indicatorWeight U) := by
  have hhi : 0 < (1 + δ') * lo := by positivity
  have hg : Measurable fun μ => (indicatorWeight U μ : ℝ) := (measurable_real_toNNReal.indicator hU).coe_nnreal_real
  have hb : ∀ μ, (indicatorWeight U μ : ℝ) ≤ (1 + δ') * lo := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [indicatorWeight, Set.indicator_of_mem hμ]
      rw [Real.coe_toNNReal _ (by linarith [(hUSubsetIcc hμ).1])]
      exact (hUSubsetIcc hμ).2
    · simp only [indicatorWeight, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact hhi.le
  have hI1 : Integrable (fun μ => (indicatorWeight U μ : ℝ)) (logMeasure p) :=
    integrable_of_bounded hg _ fun μ => by rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact hb μ
  have hI2 : Integrable (fun μ => (indicatorWeight U μ : ℝ) * indicatorWeight U μ) (logMeasure p) :=
    integrable_of_bounded (hg.mul hg) (((1 + δ') * lo) * ((1 + δ') * lo)) fun μ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hb μ) (hb μ) (NNReal.coe_nonneg _) hhi.le
  have e1 : r * weightMass p (indicatorWeight U) * (1 - δ') = ∫ μ, r * (indicatorWeight U μ : ℝ) * (1 - δ') ∂logMeasure p := by
    rw [integral_mul_const, integral_const_mul]
    rfl
  have e2 : r / ((1 + δ') * lo) * weightInner p (indicatorWeight U) (indicatorWeight U) =
      ∫ μ, r / ((1 + δ') * lo) * ((indicatorWeight U μ : ℝ) * indicatorWeight U μ) ∂logMeasure p := by
    rw [integral_const_mul]
    rfl
  have hMulLogInt : r * weightMass p (indicatorWeight U) = ∫ μ, r * (indicatorWeight U μ : ℝ) ∂logMeasure p := by
    rw [integral_const_mul]
    rfl
  rw [e1, e2, hMulLogInt]
  constructor
  · refine integral_mono ((hI1.const_mul r).mul_const _) (hI2.const_mul _) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [indicatorWeight, Set.indicator_of_mem hμ]
      have hLoLe7 := (hUSubsetIcc hμ).1
      rw [Real.coe_toNNReal _ (by linarith)]
      have h1 : (1 - δ') * ((1 + δ') * lo) ≤ μ := by nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
      rw [div_mul_eq_mul_div, le_div_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [indicatorWeight, Set.indicator_of_notMem hμ]
  · refine integral_mono (hI2.const_mul _) (hI1.const_mul r) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [indicatorWeight, Set.indicator_of_mem hμ]
      have hLoLe7 := (hUSubsetIcc hμ).1
      have hLeHi := (hUSubsetIcc hμ).2
      rw [Real.coe_toNNReal _ (by linarith)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left hLeHi (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [indicatorWeight, Set.indicator_of_notMem hμ]

theorem projective_indicator_estimate (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : Uniform2 (pair2 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {lo δ' : ℝ} (hlo : 0 < lo)
    (hDeltaNonneg10 : 0 ≤ δ') (hUSubsetIcc : U ⊆ Set.Icc lo ((1 + δ') * lo)) {m : ℕ} (hm : m < n) {v : OnePoint (ZMod p)}
    (hWitness : v ∉ N') {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0}
    (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {radiusFn2 : ℝ → ℝ≥0} (hRadiusLe9 : ∀ μ ∈ U, (radiusFn2 μ : ℝ) ≤ μ)
    (hSumLe30 : ∀ μ ∈ U, c m μ + radiusFn2 μ ≤ a m μ)
    (hRhoCases : (∃ t : ℝ≥0, ∀ μ ∈ admissibleInterval p, radiusFn2 μ ≤ t ∧ t ≤ a (n - 1) μ) ∨
      ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) :
    blockMinGram p n (a + c) (prefixProfile m (indicatorWeight U)) + weightInner p (ZeroEstimates.cut2 p (c m)) (indicatorWeight U) +
        ((⨅ μ : U, radiusFn2 μ : ℝ≥0) : ℝ) * weightMass p (indicatorWeight U) *
          (1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ') ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L') (averagedProjectiveFiltration S n N' U m E₁ E₂) := by
  set r : ℝ≥0 := ⨅ μ : U, radiusFn2 μ with hrDef
  set hi : ℝ := (1 + δ') * lo with hContEq
  have hhi : 0 < hi := by positivity
  have hLoLeHi : lo ≤ hi := by nlinarith
  have hrLeHi : (r : ℝ) ≤ hi := coe_iInf_le_of_forall_le hhi.le fun μ hμ => (hRadiusLe9 μ hμ).trans (hUSubsetIcc hμ).2
  have hℓ : 0 ≤ weightMass p (indicatorWeight U) := integral_nonneg fun μ => NNReal.coe_nonneg _
  have hMulLogIntNonneg : 0 ≤ (r : ℝ) * weightMass p (indicatorWeight U) := mul_nonneg r.coe_nonneg hℓ
  have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hε : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  rcases hRhoCases with ⟨t, ht⟩ | hint
  · have hra : ∀ μ ∈ admissibleInterval p, r ≤ a (n - 1) μ := by
      intro μ hμ
      refine le_trans ?_ (ht μ hμ).2
      have h := coe_iInf_le_of_forall_le (U := U) (f := radiusFn2) t.coe_nonneg fun μ' hμ' =>
        NNReal.coe_le_coe.2 (ht μ' (hUI hμ')).1
      exact_mod_cast h
    have hCPlusRLeA : ∀ μ ∈ U, c m μ + r ≤ a m μ := fun μ hμ =>
      (add_le_add le_rfl (iInf_le_of_mem (f := radiusFn2) hμ)).trans (hSumLe30 μ hμ)
    refine le_trans ?_ (pairing_lower_of_gap S hW hU hUI hlo hUSubsetIcc hm hk hE hWitness hF ha hc hrLeHi hra hCPlusRLeA)
    have h1 : 0 ≤ 1 - lo / hi := by
      rw [sub_nonneg, div_le_one hhi]
      exact hLoLeHi
    have h2 : 1 - lo / hi ≤ δ' := by
      rw [sub_le_comm, le_div_iff₀ hhi]
      nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
    have key : 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' ≤
        1 - 3 * (N'.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * m + 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 3 - (2 * m + 1)) hDeltaNonneg10,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 2 - 3) hε]
    nlinarith [mul_le_mul_of_nonneg_left key hMulLogIntNonneg]
  · set θ : ℝ≥0 := r / hi.toNNReal with hwDef2
    have hThetaEqDiv : (θ : ℝ) = r / hi := by
      rw [hwDef2, NNReal.coe_div, Real.coe_toNNReal _ hhi.le]
    have hθ : θ ≤ 1 := by
      rw [← NNReal.coe_le_coe, hThetaEqDiv, NNReal.coe_one, div_le_one hhi]
      exact hrLeHi
    have hThetaMulLeDiff : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ := by
      intro μ hμ
      have hLoLe7 := (hUSubsetIcc hμ).1
      have hLeHi := (hUSubsetIcc hμ).2
      have h1 : θ * μ.toNNReal ≤ r := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, hThetaEqDiv, Real.coe_toNNReal _ (by linarith)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
        exact mul_le_mul_of_nonneg_left hLeHi r.coe_nonneg
      exact h1.trans ((iInf_le_of_mem hμ).trans (le_tsub_of_add_le_left (hSumLe30 μ hμ)))
    refine le_trans ?_ (pairing_lower_of_ratio S hW hU hUI hlo hUSubsetIcc hm hk hE hWitness hF ha hc hint hθ hThetaMulLeDiff)
    obtain ⟨hX1, hX2⟩ := scaled_logInner_self_bounds (p := p) hU hlo hDeltaNonneg10 hUSubsetIcc r.coe_nonneg
    rw [← hContEq, ← hThetaEqDiv] at hX1 hX2
    set F : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ with hFDef3
    have hFLeOne : F ≤ 1 := by nlinarith
    have hd : 0 ≤ (r : ℝ) * weightMass p (indicatorWeight U) * ((2 * n + 3) * δ') := mul_nonneg hMulLogIntNonneg (by positivity)
    have e : (r : ℝ) * weightMass p (indicatorWeight U) * (F - (2 * n + 3) * δ') =
        (r : ℝ) * weightMass p (indicatorWeight U) * F - (r : ℝ) * weightMass p (indicatorWeight U) * ((2 * n + 3) * δ') := by ring
    rw [e]
    by_cases hF0 : 0 ≤ F
    · have h3 := mul_le_mul_of_nonneg_right hX1 hF0
      have h4 : (r : ℝ) * weightMass p (indicatorWeight U) * δ' * F ≤ (r : ℝ) * weightMass p (indicatorWeight U) * δ' :=
        mul_le_of_le_one_right (mul_nonneg hMulLogIntNonneg hDeltaNonneg10) hFLeOne
      have h5 : (r : ℝ) * weightMass p (indicatorWeight U) * δ' ≤ (r : ℝ) * weightMass p (indicatorWeight U) * ((2 * n + 3) * δ') :=
        mul_le_mul_of_nonneg_left (by nlinarith) hMulLogIntNonneg
      nlinarith
    · have h3 := mul_le_mul_of_nonpos_right hX2 (le_of_lt (not_le.1 hF0))
      nlinarith

end ZeroEstimates.Cone.WindowPartition
