/- Reading edition
Decomposes successive differences of decreasing profiles into measurable overlap weights
and uses their vanishing properties to establish a shifted digit combination relation.
-/

module
public import P.AuxiliaryBounds.F.FlatSubconeBoxSumOrder

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.Order
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace PrimeCoordinates.DigitPartitions

variable {p : ℕ} [Fact p.Prime]

def extendedProfile (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ≥0 :=
  if j = 0 then max (ZeroEstimates.cut2 p (a 0) μ) (ZeroEstimates.cut2 p (c 0) μ) else ZeroEstimates.cut2 p (a (j - 1)) μ

def profileOverlap (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j j' : ℕ) (μ : ℝ) : ℝ≥0 :=
  IntervalOverlap.overlap2 (extendedProfile p a c (j + 1) μ) (extendedProfile p a c j μ) (extendedProfile p c a (j' + 1) μ) (extendedProfile p c a j' μ)

variable {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

open Classical in
theorem cut_out_weight_apply (f : ℝ → ℝ≥0) (μ : ℝ) : ZeroEstimates.cut2 p f μ = if μ ∈ admissibleInterval p then f μ else 0 := by
  simp [ZeroEstimates.cut2, Set.indicator_apply]

theorem profile_antitone (ha : IsDecreasingProfile n a) (μ : ℝ) : Antitone fun m => a m μ :=
  antitone_nat_of_succ_le fun m => ha.2.2.1 m μ

theorem extendedProfile_antitone (ha : IsDecreasingProfile n a) (μ : ℝ) : Antitone fun j => extendedProfile p a c j μ := by
  refine antitone_nat_of_succ_le fun j => ?_
  rcases j with _ | j
  · simp [extendedProfile, le_max_left]
  · simp only [extendedProfile, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, cut_out_weight_apply]
    split_ifs
    · exact ha.2.2.1 j μ
    · exact le_rfl

theorem extendedProfile_succ_eq_zero (ha : IsDecreasingProfile n a) (μ : ℝ) : extendedProfile p a c (n + 1) μ = 0 := by
  simp [extendedProfile, ha.2.2.2 n le_rfl, cut_out_weight_apply]

theorem extendedProfile_zero_comm (μ : ℝ) : extendedProfile p a c 0 μ = extendedProfile p c a 0 μ := by
  simp [extendedProfile, max_comm]

theorem cut_difference_eq_sum_overlap_row (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (m : ℕ) :
    ZeroEstimates.cut2 p (a m - a (m + 1)) = ∑ j' ∈ Finset.range (n + 1), profileOverlap p a c (m + 1) j' := by
  funext μ
  rw [Finset.sum_apply]
  simp only [profileOverlap]
  rw [IntervalOverlap.sum_range_overlap_right (extendedProfile_antitone ha μ) (extendedProfile_antitone hc μ) (extendedProfile_zero_comm μ) (extendedProfile_succ_eq_zero hc μ)]
  simp only [extendedProfile, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, cut_out_weight_apply, Pi.sub_apply]
  split_ifs <;> simp

theorem cut_difference_eq_sum_overlap_column (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (m' : ℕ) :
    ZeroEstimates.cut2 p (c m' - c (m' + 1)) = ∑ j ∈ Finset.range (n + 1), profileOverlap p a c j (m' + 1) := by
  funext μ
  rw [Finset.sum_apply]
  simp only [profileOverlap]
  rw [IntervalOverlap.sum_range_overlap_left (extendedProfile_antitone ha μ) (extendedProfile_antitone hc μ) (extendedProfile_zero_comm μ) (extendedProfile_succ_eq_zero ha μ)]
  simp only [extendedProfile, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, cut_out_weight_apply, Pi.sub_apply]
  split_ifs <;> simp

theorem overlap_eq_zero_of_shift_lt (ha : IsDecreasingProfile n a) {i : ℕ} (h : ∀ m, ∀ μ ∈ admissibleInterval p, a (m + i) μ ≤ c m μ) {j j' : ℕ}
    (hjLe2 : j' + i < j) : profileOverlap p a c j j' = 0 := by
  funext μ
  apply IntervalOverlap.overlap_eq_zero_of_le
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [extendedProfile, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, cut_out_weight_apply]
  split_ifs with hμ
  · exact (profile_antitone ha μ (by omega : j' + i ≤ k)).trans (h j' μ hμ)
  · exact le_rfl

theorem measurable_cut_out_weight {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (ZeroEstimates.cut2 p f) :=
  hf.indicator (by unfold admissibleInterval; exact measurableSet_Ioo)

theorem cut_out_weight_le (f : ℝ → ℝ≥0) (μ : ℝ) : ZeroEstimates.cut2 p f μ ≤ f μ := by
  rw [cut_out_weight_apply]; split_ifs <;> simp

theorem extendedProfile_measurable (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (j : ℕ) :
    Measurable (extendedProfile p a c j) := by
  rcases j with _ | j
  · unfold extendedProfile
    simp only [↓reduceIte]
    exact (measurable_cut_out_weight (ha.1 0)).max (measurable_cut_out_weight (hc.1 0))
  · unfold extendedProfile
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact measurable_cut_out_weight (ha.1 _)

theorem profileOverlap_isWindowWeight (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (j j' : ℕ) : SupportedWeight p (profileOverlap p a c j j') := by
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ((extendedProfile_measurable ha hc j).min (extendedProfile_measurable hc ha j')).sub
      ((extendedProfile_measurable ha hc (j + 1)).max (extendedProfile_measurable hc ha (j' + 1)))
  · refine ⟨max A C, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    calc profileOverlap p a c j j' μ ≤ extendedProfile p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ extendedProfile p a c 0 μ := extendedProfile_antitone ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [extendedProfile, if_true]
        exact max_le_max ((cut_out_weight_le _ μ).trans (hA 0 μ)) ((cut_out_weight_le _ μ).trans (hC 0 μ))
  · intro μ hμ
    simp [profileOverlap, extendedProfile, cut_out_weight_apply, hμ, IntervalOverlap.overlap2]

section DenseSection
variable {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)

theorem generator_zero_weight {j : ℕ} (hj : j ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : S.G 0 n j E = 0 := by
  have h := S.level_smul (SupportedWeight.topPath (p := p)) 0 hj hE
  rw [_root_.smul_zero] at h
  rw [h, MetricCone.zero_smul']

theorem digit_relation_of_shifted_profile_le (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ admissibleInterval p, a (m + i) μ ≤ c m μ)
    (χ : ZMod (p ^ n)) : ExpansionData2.IsShiftCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (layeredDigitSum S n a) (layeredDigitSum S n c) := by
  have hγ : ∀ j j', SupportedWeight p (profileOverlap p a c j j') := profileOverlap_isWindowWeight ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), SupportedWeight p γ → l ≤ n → ∀ E : SampleDomain → ZMod (p ^ n),
      Cone (S.generators2 n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  refine ExpansionData2.IsShiftCompatible.congr (tagged_slot_box_sum S (Finset.range (n + 1))
    (x := fun j E => coneSum (Finset.range (n + 1)) fun j' => S.G (profileOverlap p a c j j') n j E)
    (y := fun j E => coneSum (Finset.range (n + 1)) fun j' => S.G (profileOverlap p a c j j') n j' E)
    (fun j hj E hE => boxSum_mem (S.generator_cone_flat_polar_and_fixed hE).1 fun j' _ =>
      gen _ _ (hγ j j') (by simp at hj; omega) E)
    (fun j _ E hE => boxSum_mem (S.generator_cone_flat_polar_and_fixed hE).1 fun j' hj' =>
      gen _ _ (hγ j j') (by simp at hj'; omega) E)
    fun j hj => tagged_slot_box_sum S (Finset.range (n + 1)) (x := fun j' => S.G (profileOverlap p a c j j') n j)
      (y := fun j' => S.G (profileOverlap p a c j j') n j')
      (fun j' _ E _ => gen _ _ (hγ j j') (by simp at hj; omega) E)
      (fun j' hj' E _ => gen _ _ (hγ j j') (by simp at hj'; omega) E) fun j' hj' => ?_) ?_ ?_
  · simp only [Finset.mem_range] at hj hj'
    by_cases hjLe2 : j ≤ j' + i
    · exact (S.sh (profileOverlap p a c j j') n j j' i (hγ j j') (by omega) (by omega) hjLe2).mul χ
    · rw [overlap_eq_zero_of_shift_lt ha h (by omega)]
      intro E E' hE
      rw [generator_zero_weight S (by omega) (ExpansionData2.nondegenerate_pair_add_mul hE _).of_pair_left, generator_zero_weight S (by omega) hE.of_pair_left,
        generator_zero_weight S (by omega) hE.snd]
  · intro E hE
    have hK := (S.generator_cone_flat_polar_and_fixed hE).1
    rw [finset_box_sum_range_succ_head hK (g := fun j => coneSum (Finset.range (n + 1)) fun j' => S.G (profileOverlap p a c j j') n j E) n
      fun j hj => boxSum_mem hK fun j' _ => gen _ _ (hγ _ _) hj E]
    beta_reduce
    rw [DigitPartitions.finsetBoxSum_eq_zero (s := Finset.range (n + 1)) (u := fun j' => S.G (profileOverlap p a c 0 j') n 0 E)
      fun j' _ => S.level_zero_eq_zero (hγ _ _) hE, zero_box]
    unfold layeredDigitSum
    refine PrimeCoordinates.finsetBoxSum_congr fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [cut_difference_eq_sum_overlap_row ha hc m, S.level_sum_eq_finset_box_sum (fun j' _ => hγ _ _) (by omega) hE]
  · intro E hE
    have hK := (S.generator_cone_flat_polar_and_fixed hE).1
    rw [box_sum_comm hK (Finset.range (n + 1)) (Finset.range (n + 1))
      (f := fun j j' => S.G (profileOverlap p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
    rw [finset_box_sum_range_succ_head hK (g := fun j' => coneSum (Finset.range (n + 1)) fun j => S.G (profileOverlap p a c j j') n j' E) n
      fun j' hj' => boxSum_mem hK fun j _ => gen _ _ (hγ _ _) hj' E]
    beta_reduce
    rw [DigitPartitions.finsetBoxSum_eq_zero (s := Finset.range (n + 1)) (u := fun j => S.G (profileOverlap p a c j 0) n 0 E)
      fun j _ => S.level_zero_eq_zero (hγ _ _) hE, zero_box]
    unfold layeredDigitSum
    refine PrimeCoordinates.finsetBoxSum_congr fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [cut_difference_eq_sum_overlap_column ha hc m, S.level_sum_eq_finset_box_sum (fun j _ => hγ _ _) (by omega) hE]

end DenseSection

end ZeroEstimates.Cone.Order
