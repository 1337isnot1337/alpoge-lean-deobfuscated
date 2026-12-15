/- Reading edition
Establishes additivity and exact distance formulas for paired cones built from adjacent
prefix profiles and their interpolations, together with Gram estimates for supported
weights.
-/

module
public import P.AuxiliaryBounds.L.LayerProfileNormComputations
public import P.AuxiliaryBounds.S.ShearPairShiftedSteps

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime]

def IsBoundedWindowWeight (p : ℕ) (γ : ℝ → ℝ≥0) : Prop :=
  Measurable γ ∧ (∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) ∧ ∀ μ ∉ admissibleInterval p, γ μ = 0

theorem IsBoundedWindowWeight.add {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWindowWeight p γ) (h' : IsBoundedWindowWeight p γ') : IsBoundedWindowWeight p (γ + γ') := by
  obtain ⟨hm, ⟨B, hB⟩, hWitness⟩ := h
  obtain ⟨hm', ⟨B', hB'⟩, hv'⟩ := h'
  refine ⟨hm.add hm', ⟨B + B', fun μ => add_le_add (hB μ) (hB' μ)⟩, fun μ hμ => ?_⟩
  simp [hWitness μ hμ, hv' μ hμ]

theorem IsBoundedWindowWeight.sum2 {ι : Type} {t : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ t, IsBoundedWindowWeight p (γ i)) :
    IsBoundedWindowWeight p (∑ i ∈ t, γ i) := by
  classical
  revert h
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · refine ⟨?_, ⟨0, fun μ => ?_⟩, fun μ _ => ?_⟩
    · simp only [Finset.sum_empty]
      exact measurable_const
    · simp
    · simp
  · rw [Finset.sum_insert ha]
    exact IsBoundedWindowWeight.add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsBoundedWindowWeight.sub2 {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWindowWeight p γ) (h' : Measurable γ') : IsBoundedWindowWeight p (γ - γ') := by
  obtain ⟨hm, ⟨B, hB⟩, hWitness⟩ := h
  refine ⟨hm.sub h', ⟨B, fun μ => (tsub_le_self).trans (hB μ)⟩, fun μ hμ => ?_⟩
  simp [hWitness μ hμ]

theorem bounded_window_weight_of_set (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) :
    IsBoundedWindowWeight p (indicatorWeight U) := by
  exact ⟨measurable_rampIndicator hU, ⟨p, torusConjugate_le_p hW hUI⟩, fun μ hμ => indicator_eq_zero_of_not_mem fun h => hμ (hUI h)⟩

theorem bounded_window_weight_scaled_indicator {η l : ℝ} (hSubset36 : joinShiftedUnit η l ⊆ admissibleInterval p) : IsBoundedWindowWeight p ((lo η l).toNNReal • windowWeight η l) := by
  have hA := supportedWeight_window hSubset36
  have h1 : ∀ μ, windowWeight η l μ ≤ 1 := fun μ => by
    unfold windowWeight
    by_cases hμ : μ ∈ joinShiftedUnit η l
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  refine ⟨hA.1.1.const_smul _, ⟨(lo η l).toNNReal, fun μ => ?_⟩, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_right zero_le (h1 μ)
  · simp [hA.2 μ hμ]

variable {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ} {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {m : ℕ}

private def scaledLastStep (m : ℕ) (d : ℝ≥0) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then γ else if i = m then d • γ else 0

private theorem is_decreasing_partial_profile {γ : ℝ → ℝ≥0} (hγ : IsBoundedWindowWeight p γ) {n m : ℕ} (hm : m < n) {d : ℝ≥0} (hd : d ≤ 1) :
    IsDecreasingProfile n (scaledLastStep m d γ) := by
  obtain ⟨hg, ⟨B, hB⟩, -⟩ := hγ
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold scaledLastStep; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold scaledLastStep; split_ifs
    · exact hB μ
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le hd).trans (hB μ)
    · exact zero_le
  · unfold scaledLastStep; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | omega | exact le_rfl | exact zero_le | exact mul_le_of_le_one_left zero_le hd
  · unfold scaledLastStep; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

private theorem partial_profile_add (m : ℕ) (d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    scaledLastStep m d (γ + γ') = scaledLastStep m d γ + scaledLastStep m d γ' := by
  funext i
  simp only [Pi.add_apply]
  unfold scaledLastStep
  split_ifs <;> simp [smul_add]

private theorem partial_profile_zero (m : ℕ) (d : ℝ≥0) : scaledLastStep m d 0 = 0 := by
  funext i
  unfold scaledLastStep
  split_ifs <;> simp

private theorem partial_profile_mono_coeff {m : ℕ} {γ : ℝ → ℝ≥0} {d d' : ℝ≥0} (h : d ≤ d') (i : ℕ) (μ : ℝ) :
    scaledLastStep m d γ i μ ≤ scaledLastStep m d' γ i μ := by
  unfold scaledLastStep
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

private theorem prefix_mix_eq_partial_profile {m : ℕ} {γ : ℝ → ℝ≥0} {c d : ℝ≥0} (hcd : c + d = 1) :
    c • prefixProfile m γ + d • prefixProfile (m + 1) γ = scaledLastStep m d γ := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply]
  unfold prefixProfile scaledLastStep
  split_ifs <;> first | omega | rw [← add_smul, hcd, one_smul] | simp

private theorem prefix_succ_eq_partial_one (m : ℕ) (γ : ℝ → ℝ≥0) : prefixProfile (m + 1) γ = scaledLastStep m 1 γ := by
  funext i
  unfold prefixProfile scaledLastStep
  split_ifs <;> first | omega | simp

private theorem prefix_eq_partial_zero (m : ℕ) (γ : ℝ → ℝ≥0) : prefixProfile m γ = scaledLastStep m 0 γ := by
  funext i
  unfold prefixProfile scaledLastStep
  split_ifs <;> first | omega | simp

private theorem log_inner_smul_smul (c d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    weightInner p (c • γ) (d • γ') = (c : ℝ) * d * weightInner p γ γ' := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem log_dist_sq_smul (c : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    weightDistSq p (c • γ) (c • γ') = (c : ℝ) ^ 2 * weightDistSq p γ γ' := by
  unfold weightDistSq
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem log_dist_sq_zero_zero : weightDistSq p 0 0 = 0 := by
  unfold weightDistSq
  simp

private theorem log_inner_nonneg (γ γ' : ℝ → ℝ≥0) : 0 ≤ weightInner p γ γ' :=
  integral_nonneg fun μ => by positivity

private theorem partial_profile_zero_off_window {m : ℕ} {d : ℝ≥0} {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ admissibleInterval p, γ μ = 0) (i : ℕ) :
    ∀ μ ∉ admissibleInterval p, scaledLastStep m d γ i μ = 0 := fun μ hμ => by
  unfold scaledLastStep
  split_ifs <;> simp [h μ hμ]

private theorem block_gram_partial_profiles {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWindowWeight p γ) (hγ' : IsBoundedWindowWeight p γ') (hm : m < n)
    (d d' : ℝ≥0) : blockMinGram p n (scaledLastStep m d γ) (scaledLastStep m d' γ') = ((m : ℝ) + (d : ℝ) * d') * weightInner p γ γ' := by
  unfold blockMinGram
  have hi : ∀ i, weightInner p (ZeroEstimates.cut2 p (scaledLastStep m d γ i)) (ZeroEstimates.cut2 p (scaledLastStep m d' γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) * d' else 0) * weightInner p γ γ' := fun i => by
    rw [cutOut_eq_self_of_supported (partial_profile_zero_off_window hγ.2.2 i), cutOut_eq_self_of_supported (partial_profile_zero_off_window hγ'.2.2 i)]
    unfold scaledLastStep
    split_ifs
    · ring
    · rw [log_inner_smul_smul]
    · rw [logInner_zero]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, sum_range_piecewise_eq hm]
  ring

private theorem dist_sq_partial_profiles {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWindowWeight p γ) (hγ' : IsBoundedWindowWeight p γ') (hm : m < n)
    (d : ℝ≥0) : logDistanceSq2 p n (scaledLastStep m d γ) (scaledLastStep m d γ') = ((m : ℝ) + (d : ℝ) ^ 2) * weightDistSq p γ γ' := by
  unfold logDistanceSq2
  have hi : ∀ i, weightDistSq p (ZeroEstimates.cut2 p (scaledLastStep m d γ i)) (ZeroEstimates.cut2 p (scaledLastStep m d γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) ^ 2 else 0) * weightDistSq p γ γ' := fun i => by
    rw [cutOut_eq_self_of_supported (partial_profile_zero_off_window hγ.2.2 i), cutOut_eq_self_of_supported (partial_profile_zero_off_window hγ'.2.2 i)]
    unfold scaledLastStep
    split_ifs
    · ring
    · rw [log_dist_sq_smul]
    · rw [log_dist_sq_zero_zero]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, sum_range_piecewise_eq hm]
  ring

def adjacentCone (S : Scheme2 D) (n m : ℕ) (γ : ℝ → ℝ≥0) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (v : OnePoint (ZMod p)) : W.M.F :=
  pairedCone S n (prefixProfile (m + 1) γ) (prefixProfile m γ) E₁ E₂ v

def interpolatedCone (S : Scheme2 D) (n m : ℕ) (ε : ℝ≥0) (γ : ℝ → ℝ≥0) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  pairedCone S n (ε • prefixProfile m γ + (1 - ε) • prefixProfile (m + 1) γ) ((1 - ε) • prefixProfile m γ + ε • prefixProfile (m + 1) γ) E₁ E₂ v

private theorem adjacent_cone_eq_partial (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    adjacentCone S n m γ E₁ E₂ v = pairedCone S n (scaledLastStep m 1 γ) (scaledLastStep m 0 γ) E₁ E₂ v := by
  unfold adjacentCone
  rw [prefix_succ_eq_partial_one, prefix_eq_partial_zero]

private theorem interpolated_cone_eq_partial {ε : ℝ≥0} (hε : ε ≤ 1) (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    interpolatedCone S n m ε γ E₁ E₂ v = pairedCone S n (scaledLastStep m (1 - ε) γ) (scaledLastStep m ε γ) E₁ E₂ v := by
  unfold interpolatedCone
  rw [prefix_mix_eq_partial_profile (add_tsub_cancel_of_le hε), prefix_mix_eq_partial_profile (tsub_add_cancel_of_le hε)]

private theorem paired_cone_zero_zero (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) : pairedCone S n 0 0 E₁ E₂ v = 0 := by
  obtain ⟨hL, -, -⟩ := nondegenerate_shear (p := p) hE v
  unfold pairedCone component2
  rw [layered_digit_sum_zero S hL.of_pair_left, layered_digit_sum_zero S hL.snd, box_zero]

theorem paired_set_cone_eq_interpolated (U : Set ℝ) {ε : ℝ≥0} (hε : ε ≤ 1) (v : OnePoint (ZMod p)) :
    pairedCone S n (complementaryLayerProfile U m ε) (partialLayerProfile U m ε) E₁ E₂ v = interpolatedCone S n m ε (indicatorWeight U) E₁ E₂ v := by
  rw [interpolated_cone_eq_partial S hε]
  rfl

theorem adjacent_cone_add {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWindowWeight p γ) (hγ' : IsBoundedWindowWeight p γ') (hm : m < n)
    (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    adjacentCone S n m (γ + γ') E₁ E₂ v = adjacentCone S n m γ E₁ E₂ v ⊞₂ adjacentCone S n m γ' E₁ E₂ v := by
  rw [adjacent_cone_eq_partial, adjacent_cone_eq_partial, adjacent_cone_eq_partial, partial_profile_add, partial_profile_add]
  exact projectiveForm_add_profiles S (is_decreasing_partial_profile hγ hm le_rfl) (is_decreasing_partial_profile hγ' hm le_rfl) (is_decreasing_partial_profile hγ hm zero_le)
    (is_decreasing_partial_profile hγ' hm zero_le) hE v

theorem interpolated_cone_add {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWindowWeight p γ) (hγ' : IsBoundedWindowWeight p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    interpolatedCone S n m ε (γ + γ') E₁ E₂ v = interpolatedCone S n m ε γ E₁ E₂ v ⊞₂ interpolatedCone S n m ε γ' E₁ E₂ v := by
  rw [interpolated_cone_eq_partial S hε, interpolated_cone_eq_partial S hε, interpolated_cone_eq_partial S hε, partial_profile_add, partial_profile_add]
  exact projectiveForm_add_profiles S (is_decreasing_partial_profile hγ hm tsub_le_self) (is_decreasing_partial_profile hγ' hm tsub_le_self) (is_decreasing_partial_profile hγ hm hε)
    (is_decreasing_partial_profile hγ' hm hε) hE v

theorem gram_interpolated_cone {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWindowWeight p γ) (hγ' : IsBoundedWindowWeight p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1 - ε) (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    pairing2 (interpolatedCone S n m ε γ E₁ E₂ v) (interpolatedCone S n m ε γ' E₁ E₂ v) =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * weightInner p γ γ' := by
  have hEpsLeOne : ε ≤ 1 := hε.trans tsub_le_self
  rw [interpolated_cone_eq_partial S hEpsLeOne, interpolated_cone_eq_partial S hEpsLeOne,
    gram_projectiveForm_same S (is_decreasing_partial_profile hγ hm tsub_le_self) (is_decreasing_partial_profile hγ' hm tsub_le_self) (is_decreasing_partial_profile hγ hm hEpsLeOne)
      (is_decreasing_partial_profile hγ' hm hEpsLeOne) (fun i μ _ => partial_profile_mono_coeff hε i μ) (fun i μ _ => partial_profile_mono_coeff hε i μ) hE v,
    block_gram_partial_profiles hγ hγ' hm, block_gram_partial_profiles hγ hγ' hm]
  ring

theorem dist_sq_interpolated_cone {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWindowWeight p γ) (hγ' : IsBoundedWindowWeight p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (interpolatedCone S n m ε γ E₁ E₂ v) (interpolatedCone S n m ε γ' E₁ E₂ v) ^ 2 =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * weightDistSq p γ γ' := by
  rw [interpolated_cone_eq_partial S hε, interpolated_cone_eq_partial S hε,
    SaturatedFiltration.dist_sq_shiftedStep_eq S (is_decreasing_partial_profile hγ hm tsub_le_self) (is_decreasing_partial_profile hγ hm hε)
      (is_decreasing_partial_profile hγ' hm tsub_le_self) (is_decreasing_partial_profile hγ' hm hε) hE v,
    dist_sq_partial_profiles hγ hγ' hm, dist_sq_partial_profiles hγ hγ' hm]
  ring

theorem dist_sq_adjacent_cone {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWindowWeight p γ) (hγ' : IsBoundedWindowWeight p γ') (hm : m < n)
    (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (adjacentCone S n m γ E₁ E₂ v) (adjacentCone S n m γ' E₁ E₂ v) ^ 2 = (2 * m + 1) * weightDistSq p γ γ' := by
  rw [adjacent_cone_eq_partial, adjacent_cone_eq_partial,
    SaturatedFiltration.dist_sq_shiftedStep_eq S (is_decreasing_partial_profile hγ hm le_rfl) (is_decreasing_partial_profile hγ hm zero_le)
      (is_decreasing_partial_profile hγ' hm le_rfl) (is_decreasing_partial_profile hγ' hm zero_le) hE v,
    dist_sq_partial_profiles hγ hγ' hm, dist_sq_partial_profiles hγ hγ' hm]
  push_cast
  ring

theorem sum_gram_le_gram_interpolated_sum {ι : Type} (t : Finset ι) {γ : ι → ℝ → ℝ≥0} (hγ : ∀ i ∈ t, IsBoundedWindowWeight p (γ i))
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) (hE : Uniform2 (pair2 E₁ E₂)) (u : W.M.F) (v : OnePoint (ZMod p)) :
    ∑ i ∈ t, pairing2 u (interpolatedCone S n m ε (γ i) E₁ E₂ v) ≤ pairing2 u (interpolatedCone S n m ε (∑ i ∈ t, γ i) E₁ E₂ v) := by
  classical
  revert hγ
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · rw [Finset.sum_empty, Finset.sum_empty, interpolated_cone_eq_partial S hε, partial_profile_zero, partial_profile_zero, paired_cone_zero_zero S hE v,
      inner_zero_right2]
  · have hs : ∀ i ∈ s, IsBoundedWindowWeight p (γ i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      interpolated_cone_add S (h a (Finset.mem_insert_self a s)) (IsBoundedWindowWeight.sum2 hs) hm hε hE v]
    linarith [ih hs, inner_box_left_of_compatible u (interpolatedCone S n m ε (γ a) E₁ E₂ v) (interpolatedCone S n m ε (∑ i ∈ s, γ i) E₁ E₂ v)]

theorem gram_adjacent_cone_nonneg {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWindowWeight p γ) (hγ' : IsBoundedWindowWeight p γ') (hm : m < n)
    (hE : Uniform2 (pair2 E₁ E₂)) (w v : OnePoint (ZMod p)) :
    0 ≤ pairing2 (adjacentCone S n m γ E₁ E₂ w) (adjacentCone S n m γ' E₁ E₂ v) := by
  rw [adjacent_cone_eq_partial, adjacent_cone_eq_partial]
  have hGammaZeroLeOne : ∀ i, ∀ μ ∈ admissibleInterval p, scaledLastStep m 0 γ i μ ≤ scaledLastStep m 1 γ i μ := fun i μ _ => partial_profile_mono_coeff zero_le i μ
  have hGammaPrimeZeroLeOne : ∀ i, ∀ μ ∈ admissibleInterval p, scaledLastStep m 0 γ' i μ ≤ scaledLastStep m 1 γ' i μ := fun i μ _ => partial_profile_mono_coeff zero_le i μ
  by_cases hwv : w = v
  · subst hwv
    rw [gram_projectiveForm_same S (is_decreasing_partial_profile hγ hm le_rfl) (is_decreasing_partial_profile hγ' hm le_rfl) (is_decreasing_partial_profile hγ hm zero_le)
      (is_decreasing_partial_profile hγ' hm zero_le) hGammaZeroLeOne hGammaPrimeZeroLeOne hE w, block_gram_partial_profiles hγ hγ' hm, block_gram_partial_profiles hγ hγ' hm]
    have := log_inner_nonneg (p := p) γ γ'
    positivity
  · rw [gram_projectiveForm_distinct S (is_decreasing_partial_profile hγ hm le_rfl) (is_decreasing_partial_profile hγ' hm le_rfl) (is_decreasing_partial_profile hγ hm zero_le)
      (is_decreasing_partial_profile hγ' hm zero_le) hGammaZeroLeOne hGammaPrimeZeroLeOne hE hwv, block_gram_partial_profiles hγ hγ' hm, block_gram_partial_profiles hγ hγ' hm]
    have := log_inner_nonneg (p := p) γ γ'
    positivity

end ZeroEstimates.Cone
