/- Reading edition
Develops indicator tower profiles on admissible windows, showing they are measurable,
admissible and decreasing after scaling. It computes block Gram sums and cut
decompositions, and proves stabilizer invariance and scaling of pair combinations.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveFiltrationOfPairedCones
public import P.AuxiliaryBounds.C.ConeMixingProfilesAndEnergy
public import P.AuxiliaryBounds.P.PairedFamilyBoxOrderLemmas
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.CutDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem smul_tower_apply (U : Set ℝ) (t : ℝ≥0) (j i : ℕ) (μ : ℝ) :
    (t • prefixProfile j (indicatorWeight U)) i μ = if i < j then t * indicatorWeight U μ else 0 := by
  unfold prefixProfile
  by_cases h : i < j <;> simp [h]

theorem measurable_smul_tower {U : Set ℝ} (hU : MeasurableSet U) (t : ℝ≥0) (j i : ℕ) :
    Measurable ((t • prefixProfile j (indicatorWeight U)) i) := by
  have hg : Measurable (indicatorWeight U) := measurable_real_toNNReal.indicator hU
  unfold prefixProfile
  by_cases h : i < j
  · simp [h, hg.const_smul]
  · rw [Pi.smul_apply, if_neg h, _root_.smul_zero]
    exact measurable_zero

theorem isDecreasingProfile_sub {a f : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hf : ∀ i, Measurable (f i))
    (hAntitone9 : ∀ i μ, a (i + 1) μ - f (i + 1) μ ≤ a i μ - f i μ) : IsDecreasingProfile n (a - f) := by
  obtain ⟨hm, ⟨B, hB⟩, -, hz⟩ := ha
  refine ⟨fun i => (hm i).sub (hf i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, hAntitone9, fun i hi => ?_⟩
  funext μ
  simp [hz i hi]

theorem layeredDigitSum_extract_window {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {ω : ℝ≥0}
    (hω : ∀ μ ∈ U, a m μ - c m μ = ω * μ.toNNReal) :
    IsDecreasingProfile n (a - min ω 1 • prefixProfile (m + 1) (indicatorWeight U)) ∧ IsDecreasingProfile n (c - min ω 1 • prefixProfile m (indicatorWeight U)) ∧
      (∀ i, ∀ μ ∈ admissibleInterval p, (c - min ω 1 • prefixProfile m (indicatorWeight U)) i μ ≤ (a - min ω 1 • prefixProfile (m + 1) (indicatorWeight U)) i μ) ∧
      min ω 1 • prefixProfile (m + 1) (indicatorWeight U) + (a - min ω 1 • prefixProfile (m + 1) (indicatorWeight U)) = a ∧
      min ω 1 • prefixProfile m (indicatorWeight U) + (c - min ω 1 • prefixProfile m (indicatorWeight U)) = c := by
  set θ := min ω 1 with hθ
  have hThetaLeOmega : θ ≤ ω := min_le_left _ _
  have hanti : ∀ μ {i j : ℕ}, i ≤ j → a j μ ≤ a i μ := fun μ i j h =>
    antitone_nat_of_succ_le (f := fun k => a k μ) (fun k => ha.2.2.1 k μ) h
  have hIndicatorZeroOutside : ∀ μ, μ ∉ U → indicatorWeight U μ = 0 := fun μ hμ => Set.indicator_of_notMem hμ _
  have key : ∀ μ ∈ U, c m μ + θ * indicatorWeight U μ ≤ a m μ := by
    intro μ hμ
    have hca := (hac m μ (hUI hμ)).1
    have h1 : θ * indicatorWeight U μ ≤ a m μ - c m μ := by
      rw [hω μ hμ, indicatorWeight, Set.indicator_of_mem hμ]
      exact mul_le_mul_of_nonneg_right hThetaLeOmega zero_le
    calc c m μ + θ * indicatorWeight U μ ≤ c m μ + (a m μ - c m μ) := add_le_add le_rfl h1
      _ = a m μ := add_tsub_cancel_of_le hca
  have hThetaIndicatorLeA : ∀ i, ∀ μ ∈ U, i ≤ m → θ * indicatorWeight U μ ≤ a i μ := fun i μ hμ hi =>
    (le_add_self.trans (key μ hμ)).trans (hanti μ hi)
  have hThetaIndicatorLeC : ∀ i, ∀ μ ∈ U, i < m → θ * indicatorWeight U μ ≤ c i μ := fun i μ hμ hi =>
    (hThetaIndicatorLeA (i + 1) μ hμ hi).trans ((hac i μ (hUI hμ)).2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine isDecreasingProfile_sub ha (fun i => measurable_smul_tower hU _ _ i)
      (fun i μ => ?_)
    rw [smul_tower_apply, smul_tower_apply]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((add_le_add (hac i μ (hUI hμ)).2 le_rfl).trans (key μ hμ))
      · rw [tsub_zero, tsub_zero]
        exact ha.2.2.1 i μ
    · rw [hIndicatorZeroOutside μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact ha.2.2.1 i μ
  · refine isDecreasingProfile_sub hc (fun i => measurable_smul_tower hU _ _ i)
      (fun i μ => ?_)
    rw [smul_tower_apply, smul_tower_apply]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : m = i + 1 := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((key μ hμ).trans (hac i μ (hUI hμ)).2)
      · rw [tsub_zero, tsub_zero]
        exact hc.2.2.1 i μ
    · rw [hIndicatorZeroOutside μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact hc.2.2.1 i μ
  · intro i μ hMuMem
    simp only [Pi.sub_apply]
    rw [smul_tower_apply, smul_tower_apply]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hac i μ hMuMem).1 _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right (key μ hμ)
      · rw [tsub_zero, tsub_zero]
        exact (hac i μ hMuMem).1
    · rw [hIndicatorZeroOutside μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact (hac i μ hMuMem).1
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [smul_tower_apply]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact hThetaIndicatorLeA i μ hμ (by omega)
      · rw [hIndicatorZeroOutside μ hμ, mul_zero]
        exact zero_le
    · exact zero_le
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [smul_tower_apply]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact hThetaIndicatorLeC i μ hμ hi
      · rw [hIndicatorZeroOutside μ hμ, mul_zero]
        exact zero_le
    · exact zero_le

theorem measurableSet_admissibleWindow3 : MeasurableSet (admissibleInterval p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (supportedWeight_intervalIndicator (p := p)).1.1

theorem logInner_comm (f g : ℝ → ℝ≥0) : weightInner p f g = weightInner p g f := by
  unfold weightInner
  congr 1
  funext μ
  ring

theorem logInner_smul_right (f g : ℝ → ℝ≥0) (t : ℝ≥0) : weightInner p f (t • g) = t * weightInner p f g := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem isAdmissibleWeight_cut_out {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) :
    isAdmissibleWeight p (ZeroEstimates.cut2 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨hf.indicator measurableSet_admissibleWindow3, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ admissibleInterval p
  · simp [ZeroEstimates.cut2, Set.indicator_of_mem hμ, hB μ]
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

theorem admissible_torusConjugate {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) : isAdmissibleWeight p (indicatorWeight U) := by
  obtain ⟨hm, hb⟩ := StepProfiles.torusConjugate_measurable_le hU hUI
  exact ⟨hm, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩

theorem admissible_finset_sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ≥0} (hf : ∀ i, isAdmissibleWeight p (f i)) :
    isAdmissibleWeight p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isAdmissibleWeight.const (p := p) 0
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact (hf j).add ih

theorem logInner_finset_sum2 {ι : Type} {δ : ℝ → ℝ≥0} (hδ : isAdmissibleWeight p δ) (s : Finset ι) {f : ι → ℝ → ℝ≥0}
    (hf : ∀ i, isAdmissibleWeight p (f i)) : weightInner p δ (∑ i ∈ s, f i) = ∑ i ∈ s, weightInner p δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightInner]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, weightInner_add_right (hf j) (admissible_finset_sum s hf) hδ, ih]

theorem isDecreasingProfile_smul_tower {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {j : ℕ} (hj : j ≤ n)
    {t : ℝ≥0} (ht : t ≤ 1) : IsDecreasingProfile n (t • prefixProfile j (indicatorWeight U)) := by
  refine StepProfiles.isDecreasingProfile_smul_ramp hU hUI (fun i => if i < j then t else 0) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i hi => ?_)
  · rw [Pi.smul_apply]
    unfold prefixProfile
    split_ifs <;> simp
  · split_ifs <;> simp [ht]
  · split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · rw [if_neg (by omega)]

theorem blockMinGram_tower_eq {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n) (f : ℕ → ℝ → ℝ≥0) (x₁ : ℝ≥0)
    {g : ℕ → ℝ → ℝ≥0} (hg : ∀ i, g i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • indicatorWeight U) :
    blockMinGram p n f g = ∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (f i)) (indicatorWeight U) + x₁ * weightInner p (ZeroEstimates.cut2 p (f m)) (indicatorWeight U) := by
  unfold blockMinGram
  have hP : ∀ i, weightInner p (ZeroEstimates.cut2 p (f i)) (ZeroEstimates.cut2 p (g i)) =
      ((if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) : ℝ) * weightInner p (ZeroEstimates.cut2 p (f i)) (indicatorWeight U) := by
    intro i
    rw [hg i, StepProfiles.cutOut_smul, StepProfiles.cutOut_rampIndicator hUI, logInner_smul_right]
  have hsplit : ∀ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (f i)) (ZeroEstimates.cut2 p (g i)) =
      (if i < m then weightInner p (ZeroEstimates.cut2 p (f i)) (indicatorWeight U) else 0) +
        (if i = m then x₁ * weightInner p (ZeroEstimates.cut2 p (f i)) (indicatorWeight U) else 0) := by
    intro i _
    rw [hP i]
    rcases lt_trichotomy i m with h | h | h
    · simp [h, h.ne]
    · subst h; simp
    · simp [not_lt.2 h.le, h.ne']
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) m,
    if_pos (Finset.mem_range.2 hm), ← Finset.sum_filter]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem logInner_cut_decomp {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {f f' : ℝ → ℝ≥0}
    (hf' : Measurable f') (hb : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (t : ℝ≥0) (h : f = t • indicatorWeight U + f') :
    weightInner p (ZeroEstimates.cut2 p f) (indicatorWeight U) = weightInner p (ZeroEstimates.cut2 p f') (indicatorWeight U) + t * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  have hc : ZeroEstimates.cut2 p f = t • indicatorWeight U + ZeroEstimates.cut2 p f' := by
    rw [h]
    funext μ
    by_cases hμ : μ ∈ admissibleInterval p
    · simp [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    · have hμU : μ ∉ U := fun h' => hμ (hUI h')
      simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, indicatorWeight, hμU]
  have hγ := admissible_torusConjugate hU hUI
  have hγ' : isAdmissibleWeight p (t • indicatorWeight U) := ⟨hγ.1.const_smul t, by
    obtain ⟨B, hB⟩ := hγ.2
    refine ⟨t * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) zero_le⟩
  rw [hc, logInner_comm, weightInner_add_right hγ' (isAdmissibleWeight_cut_out hf' hb) hγ, logInner_smul_right, logInner_comm (indicatorWeight U) (ZeroEstimates.cut2 p f')]
  ring

theorem fixed_layeredDigitSum2 {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    Invariant2 E (layeredDigitSum S n a E) := by
  have h := (layered_digit_sum_truncate S ha le_rfl hE).1
  have hr : reduce2 p n ∘ E = E := by
    funext ω
    simp [reduce2]
  rwa [hr] at h

theorem polar_fixed_pairCombination {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hE : Uniform2 (pair2 E₁ E₂))
    (v : OnePoint (ZMod p)) : InFixedPolar (pairedCone S n a c E₁ E₂ v) ∧ Invariant2 (pair2 E₁ E₂) (pairedCone S n a c E₁ E₂ v) := by
  have hl := (nondegenerate_shear (p := p) hE v).1
  refine ⟨ProjectiveAction.inFixedPolar_box (equivariant_polar_layered_digit_sum S ha) (equivariant_polar_layered_digit_sum S hc) hl,
    EquivariantPartitions.fixed_box ((fixed_layeredDigitSum2 S ha hl.of_pair_left).mono ?_) ((fixed_layeredDigitSum2 S hc hl.snd).mono ?_)⟩
  · intro ω ω' h
    simp only [pair2, Prod.mk.injEq] at h
    cases v with
    | infty => simp [projectiveForm, h.2]
    | coe s => simp [projectiveForm, h.1, h.2]
  · intro ω ω' h
    simp only [pair2, Prod.mk.injEq] at h
    cases v with
    | infty => simp [projectiveCompanion, h.1]
    | coe s => simp [projectiveCompanion, h.2]

theorem pairCombination_smul {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (t : ℝ≥0)
    (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    pairedCone S n (t • a) (t • c) E₁ E₂ v = t • pairedCone S n a c E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := nondegenerate_shear (p := p) hE v
  unfold pairedCone component2
  rw [layeredDigitSum_smul S ha t hL.of_pair_left, layeredDigitSum_smul S hc t hL.snd, MetricCone.smul_box]

end ZeroEstimates.CutDecomposition
