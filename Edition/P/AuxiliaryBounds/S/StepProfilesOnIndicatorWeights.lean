/- Reading edition
Computes cut-out and inner-product identities for scaled indicator weights, evaluates
prefix and layer profiles stepwise, and verifies the decreasing-profile condition for such
step sequences.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveFiltrationWeightProfiles

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.StepProfiles
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ}

theorem cutOut_rampIndicator (hUI : U ⊆ admissibleInterval p) : ZeroEstimates.cut2 p (indicatorWeight U) = indicatorWeight U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [ZeroEstimates.cut2, Set.indicator_of_mem (hUI hμ)]
  · simp [ZeroEstimates.cut2, indicatorWeight, Set.indicator_apply, hμ]

theorem cutOut_smul (c : ℝ≥0) (γ : ℝ → ℝ≥0) : ZeroEstimates.cut2 p (c • γ) = c • ZeroEstimates.cut2 p γ := by
  funext μ
  by_cases hμ : μ ∈ admissibleInterval p <;> simp [ZeroEstimates.cut2, Set.indicator_apply, hμ]

theorem logInner_smul_smul (a b : ℝ≥0) (γ γ' : ℝ → ℝ≥0) : weightInner p (a • γ) (b • γ') = a * b * weightInner p γ γ' := by
  unfold weightInner
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem blockGram_smul_smul (hUI : U ⊆ admissibleInterval p) (n : ℕ) {f g : ℕ → ℝ → ℝ≥0} (cf cg : ℕ → ℝ≥0) (hf : ∀ i, f i = cf i • indicatorWeight U)
    (hg : ∀ i, g i = cg i • indicatorWeight U) :
    blockMinGram p n f g = (∑ i ∈ Finset.range n, (cf i * cg i : ℝ)) * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  unfold blockMinGram
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf, hg, cutOut_smul, cutOut_smul, cutOut_rampIndicator hUI, logInner_smul_smul]

theorem sum_range_step_indicator (A B : ℝ) {m n : ℕ} (hm : m < n) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨t, rfl⟩ : ∃ t, n = m + 1 + t := ⟨n - m - 1, by omega⟩
  induction t with
  | zero =>
    rw [Nat.add_zero, Finset.sum_range_succ, if_neg (lt_irrefl m), if_pos rfl]
    have : ∑ i ∈ Finset.range m, (if i < m then A else if i = m then B else 0) = ∑ _i ∈ Finset.range m, A :=
      Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi)
    rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | succ t ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih (by omega), if_neg (by omega), if_neg (by omega), add_zero]

theorem torusConjugate_measurable_le (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) :
    Measurable (indicatorWeight U) ∧ ∀ μ, indicatorWeight U μ ≤ (p : ℝ≥0) := by
  refine ⟨measurable_real_toNNReal.indicator hU, fun μ => ?_⟩
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    simp only [indicatorWeight, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    push_cast
    linarith
  · simp [indicatorWeight, hμ]

theorem isDecreasingProfile_smul_ramp (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (cf : ℕ → ℝ≥0)
    (hf : ∀ i, f i = cf i • indicatorWeight U) (hc1 : ∀ i, cf i ≤ 1) (hAntitone9 : ∀ i, cf (i + 1) ≤ cf i)
    (hz : ∀ i, n ≤ i → cf i = 0) : IsDecreasingProfile n f := by
  obtain ⟨hmeas, hMeasSpec⟩ := torusConjugate_measurable_le hU hUI
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · rw [hf]; exact hmeas.const_smul _
  · rw [hf, Pi.smul_apply, smul_eq_mul]
    calc cf i * indicatorWeight U μ ≤ 1 * p := mul_le_mul (hc1 i) (hMeasSpec μ) (by positivity) zero_le_one
      _ = p := one_mul _
  · rw [hf, hf, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hAntitone9 i) (by positivity)
  · rw [hf, hz i hi, zero_smul]

theorem sum_range_step_mul {m n : ℕ} (hm : m < n) (x₀ x₁ y₀ y₁ : ℝ≥0) :
    ∑ i ∈ Finset.range n, (((if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) : ℝ) *
      ((if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) : ℝ)) = m * ((x₀ : ℝ) * y₀) + (x₁ : ℝ) * y₁ := by
  rw [← sum_range_step_indicator ((x₀ : ℝ) * y₀) ((x₁ : ℝ) * y₁) hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem prefixProfile_succ_apply (m : ℕ) (i : ℕ) :
    prefixProfile (m + 1) (indicatorWeight U) i = (if i < m then 1 else if i = m then 1 else 0 : ℝ≥0) • indicatorWeight U := by
  unfold prefixProfile
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h, Nat.lt_succ_of_lt h]
  · simp
  · simp [not_lt.2 h.le, h.ne', show ¬ i < m + 1 by omega]

theorem prefixProfile_apply (m : ℕ) (i : ℕ) :
    prefixProfile m (indicatorWeight U) i = (if i < m then 1 else if i = m then 0 else 0 : ℝ≥0) • indicatorWeight U := by
  unfold prefixProfile
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem complementaryLayerProfile_apply (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    complementaryLayerProfile U m ε i = (if i < m then 1 else if i = m then 1 - ε else 0 : ℝ≥0) • indicatorWeight U := by
  unfold complementaryLayerProfile
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem partialLayerProfile_apply (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    partialLayerProfile U m ε i = (if i < m then 1 else if i = m then ε else 0 : ℝ≥0) • indicatorWeight U := by
  unfold partialLayerProfile
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem isDecreasingProfile_step (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m n : ℕ} (hm : m < n) {f : ℕ → ℝ → ℝ≥0}
    (x₁ : ℝ≥0) (hx : x₁ ≤ 1) (hf : ∀ i, f i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • indicatorWeight U) :
    IsDecreasingProfile n f := by
  refine isDecreasingProfile_smul_ramp hU hUI _ hf (fun i => ?_) (fun i => ?_) (fun i hi => ?_)
  · split_ifs <;> simp [hx]
  · rcases lt_trichotomy (i + 1) m with h | h | h
    · simp [h, show i < m by omega]
    · simp [h, show i < m by omega, hx]
    · simp [not_lt.2 h.le, h.ne']
  · simp [show ¬ i < m by omega, show i ≠ m by omega]

end ZeroEstimates.Cone.StepProfiles
