/- Reading edition
Defines low digit windows and their complement, computes their Gram pairings, and
reconstructs the partition element as a box sum of mutually orthogonal components.
-/

module

public import P.AuxiliaryBounds.W.WeightedTowerLevelFunctions
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ExpansionData2
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportData W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def initialWindowWeights (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowWeight η l else 0
def complementWindowWeight (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, windowWeight η l

theorem admissible_zero : isAdmissibleWeight p 0 := isAdmissibleWeight.const 0
theorem admissible_one : isAdmissibleWeight p 1 := isAdmissibleWeight.const 1
theorem admissible_sum {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0}
    (h : ∀ i ∈ s, isAdmissibleWeight p (γ i)) :
    isAdmissibleWeight p (∑ i ∈ s, γ i) :=
  Finset.sum_induction _ (isAdmissibleWeight p) (fun _ _ => isAdmissibleWeight.add) admissible_zero h
theorem initial_window_weights_admissible (l : ℝ) (j i : ℕ) : isAdmissibleWeight p (initialWindowWeights η l j i) := by
  unfold initialWindowWeights
  split_ifs
  exacts [is_admissible_weight_window_weight η l, admissible_zero]
theorem complement_window_weight_admissible : isAdmissibleWeight p (complementWindowWeight η Λ) :=
  admissible_one.sub2 (admissible_sum (p := p) fun l _ => is_admissible_weight_window_weight η l).1
theorem window_indicator_mul_self (l μ : ℝ) : windowWeight η l μ * windowWeight η l μ = windowWeight η l μ := by
  by_cases h : μ ∈ joinShiftedUnit η l <;> simp [windowWeight, h]
theorem window_indicator_mul_complement_eq_zero {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : windowWeight η l μ * complementWindowWeight η Λ μ = 0 := by
  by_cases h : μ ∈ joinShiftedUnit η l
  · simpa [windowWeight, complementWindowWeight, h, tsub_eq_zero_iff_le] using
      Finset.single_le_sum (f := (windowWeight η · μ)) (fun _ _ => zero_le) hl
  · simp [windowWeight, h]
section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi2 η l ≤ lo η l')
include hd
theorem eq_of_mem_both_windows {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ joinShiftedUnit η l)
    (hμ' : μ ∈ joinShiftedUnit η l') : l = l' :=
  le_antisymm (not_lt.1 fun e => lt_asymm (hμ'.2.trans_le (hd l' hl' l hl e)) hμ.1)
    (not_lt.1 fun e => lt_asymm (hμ.2.trans_le (hd l hl l' hl' e)) hμ'.1)
theorem window_indicator_mul_eq_zero_of_ne {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) :
    windowWeight η l μ * windowWeight η l' μ = 0 := by
  by_cases h : μ ∈ joinShiftedUnit η l
  · have h' : μ ∉ joinShiftedUnit η l' := fun h' => e (eq_of_mem_both_windows hd hl hl' h h')
    simp [windowWeight, h']
  · simp [windowWeight, h]
theorem sum_window_indicators_add_complement : ∑ l ∈ Λ, windowWeight η l + complementWindowWeight η Λ = 1 :=
  add_tsub_cancel_of_le fun μ => by
    by_cases hex : ∃ l ∈ Λ, μ ∈ joinShiftedUnit η l
    · obtain ⟨l, hl, hμ⟩ := hex
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
        simpa [windowWeight, hμ] using window_indicator_mul_eq_zero_of_ne hd hl hl' e.symm μ]
      simp [windowWeight, hμ]
    · rw [Finset.sum_apply, Finset.sum_eq_zero fun l hl => by
        simpa [windowWeight] using fun h => hex ⟨l, hl, h⟩]
      exact zero_le
end Disjoint

theorem nondegenerate_digit_family {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) : Uniform2 fun ω (q : σ × Fin n) => slotCompression p q.2 (E q.1 ω) :=
  hE.comp (uniform_fibers_equiv (((Equiv.refl σ).arrowCongr (.ofBijective _ (digits_bijective n))).trans
    (Equiv.curry _ _ _).symm))
variable (D) in
def weightedDigitCone (E : SampleDomain → ZMod (p ^ n)) : Set W.M.F :=
  {y | ∃ γ, (∀ i, isAdmissibleWeight p (γ i)) ∧ y = digitWeightedSum D n γ E}

theorem complement_window_level_def : remainingDigitSum D n η Λ = digitWeightedSum D n fun _ => complementWindowWeight η Λ := rfl
theorem weighted_digit_sum_congr {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : SampleDomain → ZMod (p ^ n)) :
    digitWeightedSum D n γ E = digitWeightedSum D n γ' E :=
  finsetBoxSum_congr fun i hi => by rw [h i (Finset.mem_range.1 hi)]
variable [W.IsDense] {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E)
include hE
theorem weighted_digit_sum_smul {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, isAdmissibleWeight p (γ i)) (c : ℝ≥0) :
    digitWeightedSum D n (c • γ) E = c • digitWeightedSum D n γ E :=
  (weighted_digit_sum_add_smul_gram h h c hE).2.1
theorem weighted_digit_sum_zero : digitWeightedSum D n 0 E = 0 := by
  simpa [MetricCone.zero_smul2] using weighted_digit_sum_smul (D := D) hE (fun _ => admissible_zero) 0
theorem flat_subcone_weighted_digit_cone : FlatSubcone (weightedDigitCone D E) := by
  obtain ⟨𝒦, hFlatFamily, mem, -⟩ :=
    D.flat (E := fun i : Fin n => slotCompression p i ∘ E)
      (hE.comp (uniform_fibers_equiv (.ofBijective _ (digits_bijective n))))
  refine hFlatFamily.of_subset2 ⟨⟨0, fun _ => admissible_zero, (weighted_digit_sum_zero hE).symm⟩, ?_, ?_⟩ ?_
  · rintro a _ ⟨γ, hγ, rfl⟩
    exact ⟨a • γ, fun i => (hγ i).smul a, (weighted_digit_sum_smul hE hγ a).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (weighted_digit_sum_add_smul_gram hγ hγ' 0 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact hFlatFamily.finsetBoxSum_mem fun i hi => mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
theorem finset_box_sum_weighted_digit_sum {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, isAdmissibleWeight p (γ q i)) :
    coneSum s (fun q => digitWeightedSum D n (γ q) E) = digitWeightedSum D n (∑ q ∈ s, γ q) E := by
  classical
  have hf := flat_subcone_weighted_digit_cone (D := D) hE
  induction s using Finset.induction_on with
  | empty => simpa using (weighted_digit_sum_zero (D := D) hE).symm
  | insert a s ha ih =>
    have hs : ∀ i, isAdmissibleWeight p ((∑ q ∈ s, γ q) i) := fun i => by
      rw [Finset.sum_apply]; exact admissible_sum fun q _ => h q i
    rw [finset_box_sum_insert_of_flat hf ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha]
    exact ((weighted_digit_sum_add_smul_gram (h a) hs 0 hE).1).symm
theorem gram_image_translated_image {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) :
    pairing2 (digitWeightedSum D n (initialWindowWeights η l j) E) (digitWeightedSum D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((windowWeight η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(weighted_digit_sum_add_smul_gram (D := D) (fun i => initial_window_weights_admissible l j i) hγ 0 hE).2.2,
    ← Finset.sum_subset (Finset.range_mono hj)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [initialWindowWeights, Finset.mem_range.1 hi]
  · intro i _ hi
    simp [initialWindowWeights, Finset.mem_range.not.1 hi]
omit hE in
theorem integral_window_indicator {l : ℝ} (h : WindowBounds p η l) : ∫ μ, (windowWeight η l μ : ℝ) ∂D.m = logWindowWidth η := by
  rw [D.measure_eq_log_measure (le_trans (by norm_num) h.hSevenLeP4)]
  exact h.integral_window_indicator.1
theorem gram_window_partition_element {l : ℝ} (h : WindowBounds p η l) {j : ℕ} (hj : j ≤ n) :
    pairing2 (digitWeightedSum D n (initialWindowWeights η l j) E) (partitionValue W E) = j * logWindowWidth η := by
  rw [← weighted_digit_sum_one_eq_partition (D := D) hE, gram_image_translated_image (D := D) hE hj fun _ => admissible_one]
  simp [integral_window_indicator h]
theorem gram_window_window_of_le {l : ℝ} (h : WindowBounds p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    pairing2 (digitWeightedSum D n (initialWindowWeights η l j) E) (digitWeightedSum D n (initialWindowWeights η l j') E) = j * logWindowWidth η := by
  rw [gram_image_translated_image (D := D) hE (hj.trans hj') fun i => initial_window_weights_admissible l j' i,
    Finset.sum_eq_card_nsmul (b := logWindowWidth η) fun i hi => ?_]
  · simp
  simp only [initialWindowWeights, if_pos ((Finset.mem_range.1 hi).trans_le hj), window_indicator_mul_self, integral_window_indicator h]
theorem gram_window_complement_eq_zero2 {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    pairing2 (digitWeightedSum D n (initialWindowWeights η l j) E) (remainingDigitSum D n η Λ E) = 0 := by
  rw [complement_window_level_def, gram_image_translated_image (D := D) hE hj fun _ => complement_window_weight_admissible]
  simp [window_indicator_mul_complement_eq_zero hl]
theorem gram_eq2 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi2 η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ)
    (hl' : l' ∈ Λ) (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    pairing2 (digitWeightedSum D n (initialWindowWeights η l j) E) (digitWeightedSum D n (initialWindowWeights η l' j') E) = 0 := by
  rw [gram_image_translated_image (D := D) hE hj fun i => initial_window_weights_admissible l' j' i]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold initialWindowWeights
  split_ifs <;> simp [window_indicator_mul_eq_zero_of_ne hd hl hl' e]
theorem window_sum_box_complement_eq_partition2 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi2 η l ≤ lo η l') :
    coneSum Finset.univ (fun l : Λ => digitWeightedSum D n (initialWindowWeights η l n) E) ⊞₂ remainingDigitSum D n η Λ E = partitionValue W E := by
  rw [finset_box_sum_weighted_digit_sum (D := D) hE _ fun q : Λ => initial_window_weights_admissible (η := η) q n, complement_window_level_def,
    ← (weighted_digit_sum_add_smul_gram (D := D) ?_ (fun _ => complement_window_weight_admissible) 0 hE).1, ← weighted_digit_sum_one_eq_partition (D := D) hE]
  · refine weighted_digit_sum_congr (fun i hi => ?_) E
    simp only [Pi.add_apply, Finset.sum_apply, initialWindowWeights, if_pos hi, Finset.sum_coe_sort Λ (windowWeight η)]
    exact sum_window_indicators_add_complement hd
  · exact fun i => by rw [Finset.sum_apply]; exact admissible_sum fun q _ => initial_window_weights_admissible _ _ _
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ExpansionData2
