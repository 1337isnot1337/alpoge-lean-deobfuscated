/- Reading edition
Shows window indicators and their complement are admissible weights forming a partition of
unity, proves the digit-sum set is a cone, and computes gram pairings of weighted digit
sums over disjoint windows.
-/

module

public import P.PrimeCoordinates.W.WeightedGeneratorCombinationsPart2
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitCombination
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def prefixWindowWeight (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
def complementWindow (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, windowIndicator η l

theorem zero_weight_admissible : isAdmissibleWeight p 0 := isAdmissibleWeight.const 0
theorem is_admissible_weight_one : isAdmissibleWeight p 1 := isAdmissibleWeight.const 1
theorem admissible_sum {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0}
    (h : ∀ i ∈ s, isAdmissibleWeight p (γ i)) :
    isAdmissibleWeight p (∑ i ∈ s, γ i) :=
  Finset.sum_induction _ (isAdmissibleWeight p) (fun _ _ => isAdmissibleWeight.add) zero_weight_admissible h
theorem is_admissible_weight_prefix_window (l : ℝ) (j i : ℕ) : isAdmissibleWeight p (prefixWindowWeight η l j i) := by
  unfold prefixWindowWeight
  split_ifs
  exacts [window_indicator_admissible η l, zero_weight_admissible]
theorem complementWindow_admissible : isAdmissibleWeight p (complementWindow η Λ) :=
  is_admissible_weight_one.sub2 (admissible_sum (p := p) fun l _ => window_indicator_admissible η l).1
theorem window_indicator_mul_self (l μ : ℝ) : windowIndicator η l μ * windowIndicator η l μ = windowIndicator η l μ := by
  by_cases h : μ ∈ joinShiftedUnit η l <;> simp [windowIndicator, h]
theorem window_mul_complement_eq_zero {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : windowIndicator η l μ * complementWindow η Λ μ = 0 := by
  by_cases h : μ ∈ joinShiftedUnit η l
  · simpa [windowIndicator, complementWindow, h, tsub_eq_zero_iff_le] using
      Finset.single_le_sum (f := (windowIndicator η · μ)) (fun _ _ => zero_le) hl
  · simp [windowIndicator, h]
section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l')
include hd
theorem window_eq_of_mem_both {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ joinShiftedUnit η l)
    (hμ' : μ ∈ joinShiftedUnit η l') : l = l' :=
  le_antisymm (not_lt.1 fun e => lt_asymm (hμ'.2.trans_le (hd l' hl' l hl e)) hμ.1)
    (not_lt.1 fun e => lt_asymm (hμ.2.trans_le (hd l hl l' hl' e)) hμ'.1)
theorem window_mul_window_eq_zero {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) :
    windowIndicator η l μ * windowIndicator η l' μ = 0 := by
  by_cases h : μ ∈ joinShiftedUnit η l
  · have h' : μ ∉ joinShiftedUnit η l' := fun h' => e (window_eq_of_mem_both hd hl hl' h h')
    simp [windowIndicator, h']
  · simp [windowIndicator, h]
theorem windows_add_complement_eq_one : ∑ l ∈ Λ, windowIndicator η l + complementWindow η Λ = 1 :=
  add_tsub_cancel_of_le fun μ => by
    by_cases hex : ∃ l ∈ Λ, μ ∈ joinShiftedUnit η l
    · obtain ⟨l, hl, hμ⟩ := hex
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
        simpa [windowIndicator, hμ] using window_mul_window_eq_zero hd hl hl' e.symm μ]
      simp [windowIndicator, hμ]
    · rw [Finset.sum_apply, Finset.sum_eq_zero fun l hl => by
        simpa [windowIndicator] using fun h => hex ⟨l, hl, h⟩]
      exact zero_le
end Disjoint

theorem nondegenerate_digit_family {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) : Uniform2 fun ω (q : σ × Fin n) => slotCompression p q.2 (E q.1 ω) :=
  hE.comp (uniform_fibers_equiv (((Equiv.refl σ).arrowCongr (.ofBijective _ (digits_bijective n))).trans
    (Equiv.curry _ _ _).symm))
variable (D) in
def digitSumSet (E : SampleDomain → ZMod (p ^ n)) : Set W.M.F :=
  {y | ∃ γ, (∀ i, isAdmissibleWeight p (γ i)) ∧ y = weighted_digit_sum_mem D n γ E}

theorem complementWindowLevel_eq : complementWindowLevel D n η Λ = weighted_digit_sum_mem D n fun _ => complementWindow η Λ := rfl
theorem weighted_digit_sum_congr {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : SampleDomain → ZMod (p ^ n)) :
    weighted_digit_sum_mem D n γ E = weighted_digit_sum_mem D n γ' E :=
  finsetBoxSum_congr fun i hi => by rw [h i (Finset.mem_range.1 hi)]
variable [W.IsDense] {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E)
include hE
theorem weighted_digit_sum_smul {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, isAdmissibleWeight p (γ i)) (c : ℝ≥0) :
    weighted_digit_sum_mem D n (c • γ) E = c • weighted_digit_sum_mem D n γ E :=
  (weighted_digit_sum_linear_and_gram h h c hE).2.1
theorem weighted_digit_sum_zero : weighted_digit_sum_mem D n 0 E = 0 := by
  simpa [MetricCone.zero_smul2] using weighted_digit_sum_smul (D := D) hE (fun _ => zero_weight_admissible) 0
theorem digitSumSet_flat : FlatSubcone (digitSumSet D E) := by
  obtain ⟨𝒦, hFlatFamily, mem, -⟩ :=
    D.flat (E := fun i : Fin n => slotCompression p i ∘ E)
      (hE.comp (uniform_fibers_equiv (.ofBijective _ (digits_bijective n))))
  refine hFlatFamily.of_subset2 ⟨⟨0, fun _ => zero_weight_admissible, (weighted_digit_sum_zero hE).symm⟩, ?_, ?_⟩ ?_
  · rintro a _ ⟨γ, hγ, rfl⟩
    exact ⟨a • γ, fun i => (hγ i).smul a, (weighted_digit_sum_smul hE hγ a).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (weighted_digit_sum_linear_and_gram hγ hγ' 0 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact hFlatFamily.finsetBoxSum_mem fun i hi => mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
theorem box_sum_weighted_digit_sums {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, isAdmissibleWeight p (γ q i)) :
    coneSum s (fun q => weighted_digit_sum_mem D n (γ q) E) = weighted_digit_sum_mem D n (∑ q ∈ s, γ q) E := by
  classical
  have hf := digitSumSet_flat (D := D) hE
  induction s using Finset.induction_on with
  | empty => simpa using (weighted_digit_sum_zero (D := D) hE).symm
  | insert a s ha ih =>
    have hs : ∀ i, isAdmissibleWeight p ((∑ q ∈ s, γ q) i) := fun i => by
      rw [Finset.sum_apply]; exact admissible_sum fun q _ => h q i
    rw [finset_box_sum_insert_of_flat hf ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha]
    exact ((weighted_digit_sum_linear_and_gram (h a) hs 0 hE).1).symm
theorem gram_image_translated_image {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) :
    pairing2 (weighted_digit_sum_mem D n (prefixWindowWeight η l j) E) (weighted_digit_sum_mem D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((windowIndicator η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(weighted_digit_sum_linear_and_gram (D := D) (fun i => is_admissible_weight_prefix_window l j i) hγ 0 hE).2.2,
    ← Finset.sum_subset (Finset.range_mono hj)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [prefixWindowWeight, Finset.mem_range.1 hi]
  · intro i _ hi
    simp [prefixWindowWeight, Finset.mem_range.not.1 hi]
omit hE in
theorem window_indicator_moments {l : ℝ} (h : WindowParameterBounds p η l) : ∫ μ, (windowIndicator η l μ : ℝ) ∂D.m = dyadicScale η := by
  rw [D.measure_eq_canonical (le_trans (by norm_num) h.hScaledBound8)]
  exact h.window_indicator_moments.1
theorem gram_lowWindow_top {l : ℝ} (h : WindowParameterBounds p η l) {j : ℕ} (hj : j ≤ n) :
    pairing2 (weighted_digit_sum_mem D n (prefixWindowWeight η l j) E) (partitionValue W E) = j * dyadicScale η := by
  rw [← weighted_digit_sum_one (D := D) hE, gram_image_translated_image (D := D) hE hj fun _ => is_admissible_weight_one]
  simp [window_indicator_moments h]
theorem gram_lowWindow_nested {l : ℝ} (h : WindowParameterBounds p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    pairing2 (weighted_digit_sum_mem D n (prefixWindowWeight η l j) E) (weighted_digit_sum_mem D n (prefixWindowWeight η l j') E) = j * dyadicScale η := by
  rw [gram_image_translated_image (D := D) hE (hj.trans hj') fun i => is_admissible_weight_prefix_window l j' i,
    Finset.sum_eq_card_nsmul (b := dyadicScale η) fun i hi => ?_]
  · simp
  simp only [prefixWindowWeight, if_pos ((Finset.mem_range.1 hi).trans_le hj), window_indicator_mul_self, window_indicator_moments h]
theorem gram_lowWindow_complement {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    pairing2 (weighted_digit_sum_mem D n (prefixWindowWeight η l j) E) (complementWindowLevel D n η Λ E) = 0 := by
  rw [complementWindowLevel_eq, gram_image_translated_image (D := D) hE hj fun _ => complementWindow_admissible]
  simp [window_mul_complement_eq_zero hl]
theorem gram_eq2 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ)
    (hl' : l' ∈ Λ) (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    pairing2 (weighted_digit_sum_mem D n (prefixWindowWeight η l j) E) (weighted_digit_sum_mem D n (prefixWindowWeight η l' j') E) = 0 := by
  rw [gram_image_translated_image (D := D) hE hj fun i => is_admissible_weight_prefix_window l' j' i]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold prefixWindowWeight
  split_ifs <;> simp [window_mul_window_eq_zero hd hl hl' e]
theorem box_lowWindows_complement_eq_top (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l') :
    coneSum Finset.univ (fun l : Λ => weighted_digit_sum_mem D n (prefixWindowWeight η l n) E) ⊞₂ complementWindowLevel D n η Λ E = partitionValue W E := by
  rw [box_sum_weighted_digit_sums (D := D) hE _ fun q : Λ => is_admissible_weight_prefix_window (η := η) q n, complementWindowLevel_eq,
    ← (weighted_digit_sum_linear_and_gram (D := D) ?_ (fun _ => complementWindow_admissible) 0 hE).1, ← weighted_digit_sum_one (D := D) hE]
  · refine weighted_digit_sum_congr (fun i hi => ?_) E
    simp only [Pi.add_apply, Finset.sum_apply, prefixWindowWeight, if_pos hi, Finset.sum_coe_sort Λ (windowIndicator η)]
    exact windows_add_complement_eq_one hd
  · exact fun i => by rw [Finset.sum_apply]; exact admissible_sum fun q _ => is_admissible_weight_prefix_window _ _ _
end AuxiliaryTheory.PrimeCoordinates.DigitCombination
