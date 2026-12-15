/- Reading edition
Establishes finiteness and integrability facts for the logarithmic measure and linearity
of the log inner product. Decomposes cell sums over window partitions, then combines these
into a lower Gram bound for a filtration cone.
-/

module
public import P.AuxiliaryBounds.C.ConeFiltrationFromWindowPartition
public import P.AuxiliaryBounds.S.StepProfilesOnIndicatorWeights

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
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

omit [Fact p.Prime] in
private theorem logMeasure_isFinite : IsFiniteMeasure (logMeasure p) := by
  constructor
  unfold logMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]


private theorem single_window_gram_ge (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : Uniform2 (pair2 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)}
    (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') :
    blockMinGram p n (a + c) (prefixProfile m (indicatorWeight U)) + weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (indicatorWeight U) ≤
      pairing2 (ProjectiveFiltration.constantLift _ (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L')) (averagedProjectiveFiltration S n N' U m E₁ E₂) := by
  have hb : IsDecreasingProfile n (prefixProfile (m + 1) (indicatorWeight U)) := isDecreasingProfile_of_subwindow hW hU hUI (by omega)
  have he : IsDecreasingProfile n (prefixProfile m (indicatorWeight U)) := isDecreasingProfile_of_subwindow hW hU hUI hm.le
  have hint : ∀ j, ∀ μ ∈ admissibleInterval p, prefixProfile m (indicatorWeight U) j μ ≤ prefixProfile (m + 1) (indicatorWeight U) j μ ∧
      prefixProfile (m + 1) (indicatorWeight U) (j + 1) μ ≤ prefixProfile m (indicatorWeight U) j μ := by
    intro j μ _
    simp only [prefixProfile]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  have hsum : ∑ j ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a j ⊓ c j))
      (ZeroEstimates.cut2 p (prefixProfile (m + 1) (indicatorWeight U) j - prefixProfile m (indicatorWeight U) j)) =
        weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (indicatorWeight U) := by
    rw [Finset.sum_eq_single m]
    · simp [prefixProfile, StepProfiles.cutOut_rampIndicator hUI]
    · intro j _ hj
      have h0 : prefixProfile (m + 1) (indicatorWeight U) j - prefixProfile m (indicatorWeight U) j = 0 := by
        simp only [prefixProfile]
        split_ifs <;> first | exact tsub_self _ | (exfalso; omega)
      rw [h0]
      simp [weightInner, ZeroEstimates.cut2]
    · intro h
      exact absurd (Finset.mem_range.2 hm) h
  have hg := avg_gram_le_gram_averaged S hW hU hUI hm hN' hE (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L')
  have hl : ∀ w ∈ N', blockMinGram p n (a + c) (prefixProfile m (indicatorWeight U)) + weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (indicatorWeight U) ≤
      pairing2 (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L') (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) := by
    intro w _
    have h := frame_gram_lower_bound S ha hc hb he hint hE hF w
    rwa [hsum] at h
  have hs := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hc0 : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
  have hk : (N'.card : ℝ)⁻¹ * N'.card = 1 := inv_mul_cancel₀ hc0.ne'
  calc blockMinGram p n (a + c) (prefixProfile m (indicatorWeight U)) + weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (indicatorWeight U)
      = (N'.card : ℝ)⁻¹ * (N'.card * (blockMinGram p n (a + c) (prefixProfile m (indicatorWeight U)) + weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (indicatorWeight U))) := by
        rw [← mul_assoc, hk, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg _))
    _ ≤ _ := hg

private theorem partition_gram_ge (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : Uniform2 (pair2 E₁ E₂)) (hC : IsDecreasingProfile n C) (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (hUMeasurable2 : ∀ i, MeasurableSet (U i)) (hPairwiseDisjoint2 : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = admissibleInterval p) (hUI : ∀ i, U i ⊆ admissibleInterval p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)}
    (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (cellSlope n U A C q.1 q.2 : ℝ) *
        (blockMinGram p n (a + c) (prefixProfile q.1 (indicatorWeight (U q.2))) + weightInner p (ZeroEstimates.cut2 p (a q.1 ⊓ c q.1)) (indicatorWeight (U q.2))) +
      blockMinGram p n (a + c) (correctedLowerProfile n U A C) ≤
    pairing2 (ProjectiveFiltration.constantLift _ (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L')) (partitionConeFiltration S n N' U A C E₁ E₂) := by
  have hφ := correctedLowerProfile_decreasing hC hUMeasurable2 hPairwiseDisjoint2 hpos hUc hAC
  unfold partitionConeFiltration coneFamily
  refine le_trans ?_ (inner_box_left_of_compatible _ _ _)
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (sum_inner_le_inner_finset_box_sum _ _ _)
    refine Finset.sum_le_sum fun q hq => ?_
    rw [inner_smul_right2]
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    exact mul_le_mul_of_nonneg_left (single_window_gram_ge S hW hN' hE (hUMeasurable2 q.2) (hUI q.2) hm ha hc hF) (NNReal.coe_nonneg _)
  · rw [ProjectiveFiltration.gram_constantLift]
    have h := frame_gram_lower_bound S ha hc hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m))
        (ZeroEstimates.cut2 p (correctedLowerProfile n U A C m - correctedLowerProfile n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [weightInner, ZeroEstimates.cut2]
    linarith

omit [Fact p.Prime] in
private theorem ae_lt_prime_logMeasure : ∀ᵐ μ : ℝ ∂(logMeasure p), μ < (p : ℝ) := by
  unfold logMeasure
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ using hμ.2

omit [Fact p.Prime] in
private theorem integrable_mul_of_bounded {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ : ℝ, μ < (p : ℝ) → g μ ≤ B') : Integrable (fun μ => (f μ : ℝ) * g μ) (logMeasure p) := by
  have := logMeasure_isFinite (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable (B * B') ?_
  filter_upwards [ae_lt_prime_logMeasure (p := p)] with μ hμ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast hfB μ) (by exact_mod_cast hgB μ hμ) (by positivity) (by positivity)

private theorem logInner_finset_sum {κ : Type} (s : Finset κ) (F : ℝ → ℝ≥0) (w : κ → ℝ≥0) (g : κ → ℝ → ℝ≥0)
    (hi : ∀ k ∈ s, Integrable (fun μ => (F μ : ℝ) * g k μ) (logMeasure p)) :
    weightInner p F (fun μ => ∑ k ∈ s, w k * g k μ) = ∑ k ∈ s, (w k : ℝ) * weightInner p F (g k) := by
  unfold weightInner
  simp only [NNReal.coe_sum, NNReal.coe_mul, Finset.mul_sum]
  rw [integral_finsetSum s fun k hk => ((hi k hk).const_mul (w k : ℝ)).congr
    (Filter.Eventually.of_forall fun μ => by dsimp only; ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

private theorem logInner_add (F g h : ℝ → ℝ≥0) (hg : Integrable (fun μ => (F μ : ℝ) * g μ) (logMeasure p))
    (hh : Integrable (fun μ => (F μ : ℝ) * h μ) (logMeasure p)) :
    weightInner p F (fun μ => g μ + h μ) = weightInner p F g + weightInner p F h := by
  unfold weightInner
  simp only [NNReal.coe_add, mul_add]
  exact integral_add hg hh

omit [Fact p.Prime] in
private theorem torusConjugate_measurable_bounded {U : Set ℝ} (hU : MeasurableSet U) :
    Measurable (indicatorWeight U) ∧ ∀ μ : ℝ, μ < (p : ℝ) → indicatorWeight U μ ≤ (p : ℝ).toNNReal := by
  refine ⟨Measurable.indicator measurable_real_toNNReal hU, fun μ hμ => ?_⟩
  by_cases h : μ ∈ U
  · simp only [indicatorWeight, Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal hμ.le
  · simp [indicatorWeight, Set.indicator_of_notMem h]

private theorem cell_sum_decomposition (hA : IsDecreasingProfile n A) (hC : IsDecreasingProfile n C)
    (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (hUMeasurable2 : ∀ i, MeasurableSet (U i)) (hPairwiseDisjoint2 : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = admissibleInterval p) (hUI : ∀ i, U i ⊆ admissibleInterval p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (cellSlope n U A C q.1 q.2 : ℝ) *
        (blockMinGram p n (a + c) (prefixProfile q.1 (indicatorWeight (U q.2))) + weightInner p (ZeroEstimates.cut2 p (a q.1 ⊓ c q.1)) (indicatorWeight (U q.2))) +
      blockMinGram p n (a + c) (correctedLowerProfile n U A C) =
    blockMinGram p n (a + c) C + ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (weightedIndicatorSum2 U (cellSlope n U A C) m) := by
  classical
  set γ := cellSlope n U A C with hGammaDef2
  have hSetEq10 : MeasurableSet (admissibleInterval p) := hUc ▸ MeasurableSet.iUnion hUMeasurable2
  obtain ⟨firstWeight, hBa⟩ := ha.2.1
  obtain ⟨cBound, hBc⟩ := hc.2.1
  have hφ := correctedLowerProfile_decreasing hC hUMeasurable2 hPairwiseDisjoint2 hpos hUc hAC
  obtain ⟨phiBound, hPhiBound⟩ := hφ.2.1
  have hCutLeSelf : ∀ (f : ℝ → ℝ≥0) μ, ZeroEstimates.cut2 p f μ ≤ f μ := fun f μ => Set.indicator_le_self _ _ μ
  have hCutMeasurable2 : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (ZeroEstimates.cut2 p f) := fun hf => hf.indicator hSetEq10
  have hF : ∀ j, Measurable (ZeroEstimates.cut2 p ((a + c) j)) ∧ ∀ μ, ZeroEstimates.cut2 p ((a + c) j) μ ≤ firstWeight + cBound := fun j =>
    ⟨hCutMeasurable2 ((ha.1 j).add (hc.1 j)), fun μ => (hCutLeSelf _ μ).trans (add_le_add (hBa j μ) (hBc j μ))⟩
  have hF' : ∀ m, Measurable (ZeroEstimates.cut2 p (a m ⊓ c m)) ∧ ∀ μ, ZeroEstimates.cut2 p (a m ⊓ c m) μ ≤ firstWeight := fun m =>
    ⟨hCutMeasurable2 ((ha.1 m).inf (hc.1 m)), fun μ => (hCutLeSelf _ μ).trans (inf_le_left.trans (hBa m μ))⟩
  have hG : ∀ (q : ℕ × ι) j, Measurable (ZeroEstimates.cut2 p (prefixProfile q.1 (indicatorWeight (U q.2)) j)) ∧
      ∀ μ : ℝ, μ < (p : ℝ) → ZeroEstimates.cut2 p (prefixProfile q.1 (indicatorWeight (U q.2)) j) μ ≤ (p : ℝ).toNNReal := fun q j => by
    have h := torusConjugate_measurable_bounded (p := p) (hUMeasurable2 q.2)
    refine ⟨hCutMeasurable2 ?_, fun μ hμ => (hCutLeSelf _ μ).trans ?_⟩
    · simp only [prefixProfile]; split_ifs
      · exact h.1
      · exact measurable_const
    · simp only [prefixProfile]; split_ifs
      · exact h.2 μ hμ
      · exact zero_le
  have hCutCExpand : ∀ j, ZeroEstimates.cut2 p (C j) = fun μ =>
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * ZeroEstimates.cut2 p (prefixProfile q.1 (indicatorWeight (U q.2)) j) μ +
        ZeroEstimates.cut2 p (correctedLowerProfile n U A C j) μ := fun j => by
    funext μ
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
      rw [← profile_reconstruct_eq hPairwiseDisjoint2 hpos hUc hAC j μ, tailProfile, add_comm, Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hjm : j < m
      · simp [prefixProfile, hjm, weightedIndicatorSum2, hGammaDef2]
      · simp [prefixProfile, hjm]
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
  have hLogInnerAddEq : ∀ j, weightInner p (ZeroEstimates.cut2 p ((a + c) j)) (ZeroEstimates.cut2 p (C j)) =
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
        weightInner p (ZeroEstimates.cut2 p ((a + c) j)) (ZeroEstimates.cut2 p (prefixProfile q.1 (indicatorWeight (U q.2)) j)) +
        weightInner p (ZeroEstimates.cut2 p ((a + c) j)) (ZeroEstimates.cut2 p (correctedLowerProfile n U A C j)) := fun j => by
    rw [hCutCExpand j, logInner_add, logInner_finset_sum]
    · exact fun q _ => integrable_mul_of_bounded (hF j).1 (hG q j).1 (hF j).2 (hG q j).2
    · refine integrable_mul_of_bounded (hF j).1 (Finset.measurable_sum _ fun q _ => measurable_const.mul (hG q j).1)
        (hF j).2 (B' := ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * (p : ℝ).toNNReal) fun μ hμ => ?_
      exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ((hG q j).2 μ hμ) (by positivity)
    · exact integrable_mul_of_bounded (hF j).1 (hCutMeasurable2 (hφ.1 j)) (hF j).2 (B' := phiBound)
        fun μ _ => (hCutLeSelf _ μ).trans (hPhiBound j μ)
  have hLogInnerInfEq : ∀ m, weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (weightedIndicatorSum2 U γ m) =
      ∑ i, (γ m i : ℝ) * weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (indicatorWeight (U i)) := fun m =>
    logInner_finset_sum (p := p) Finset.univ (ZeroEstimates.cut2 p (a m ⊓ c m)) (γ m) (fun i => indicatorWeight (U i))
      fun i _ => integrable_mul_of_bounded (hF' m).1 (torusConjugate_measurable_bounded (p := p) (hUMeasurable2 i)).1 (hF' m).2 (torusConjugate_measurable_bounded (p := p) (hUMeasurable2 i)).2
  simp only [mul_add, Finset.sum_add_distrib, blockMinGram, hLogInnerAddEq, hLogInnerInfEq, Finset.mul_sum]
  rw [Finset.sum_product (s := Finset.range n) (t := Finset.univ)
    (f := fun q : ℕ × ι => (γ q.1 q.2 : ℝ) * weightInner p (ZeroEstimates.cut2 p (a q.1 ⊓ c q.1)) (indicatorWeight (U q.2)))]
  rw [Finset.sum_comm (s := Finset.range n ×ˢ Finset.univ) (t := Finset.range n)]
  ring

omit [Fact p.Prime] in
private theorem torusConjugate_window_bounded {κ : Type} {f : κ → ℝ → ℝ} {δ' : ℝ} (hDeltaNonneg10 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : isFineWindowPartition p δ' f U) : ∃ B : ℝ≥0, ∀ μ, indicatorWeight (admissibleInterval p) μ ≤ B := by
  classical
  choose lo hlo hsub using hU.2.2.2.1
  refine ⟨(∑ i, (1 + δ') * lo i).toNNReal, fun μ => ?_⟩
  by_cases hμ : μ ∈ admissibleInterval p
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    simp only [indicatorWeight, Set.indicator_of_mem hμ]
    refine Real.toNNReal_le_toNNReal ((hsub i hi).2.trans ?_)
    exact Finset.single_le_sum (f := fun j => (1 + δ') * lo j)
      (fun j _ => mul_nonneg (by linarith) (hlo j).le) (Finset.mem_univ i)
  · simp [indicatorWeight, Set.indicator_of_notMem hμ]

omit [Fintype J] in
private theorem slope_defect_le {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} {U : ι → Set ℝ}
    (hU : isFineWindowPartition p δ' (windowProfileFamily p n A C ρ) U) (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {m : ℕ} (hm : m < n) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) :
    ((A m μ - C m μ : ℝ≥0) : ℝ) - weightedIndicatorSum2 U (cellSlope n U A C) m μ ≤ δ' * μ := by
  obtain ⟨hpos, hUI, -⟩ := fineWindowPartition_props (A := A) (C := C) (n := n) hU
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
  have hμ0 : 0 < μ := hpos i μ hi
  have hInlOnWindow : ∀ μ' ∈ admissibleInterval p, windowProfileFamily p n A C ρ (Sum.inl ⟨m, hm⟩) μ' = ((A m μ' - C m μ' : ℝ≥0) : ℝ) / μ' := by
    intro μ' hμ'
    simp only [windowProfileFamily, Sum.elim_inl, Set.indicator_of_mem hμ']
    rw [NNReal.coe_sub (hAC m μ' hμ').1]
  have hLocalLowerBound : ∀ μ' ∈ U i, windowProfileFamily p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤
      windowProfileFamily p n A C ρ (Sum.inl ⟨m, hm⟩) μ' := by
    intro μ' hμ'
    have h := abs_le.1 (hU.2.2.2.2 (Sum.inl ⟨m, hm⟩) i μ hi μ' hμ')
    linarith [h.2]
  have hw : windowProfileFamily p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤ (cellSlope n U A C m i : ℝ) := by
    have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
    have h : (windowProfileFamily p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ').toNNReal ≤ cellSlope n U A C m i := by
      unfold cellSlope
      simp only [hm, ↓reduceIte]
      refine le_ciInf fun μ' => ?_
      rw [Real.toNNReal_le_iff_le_coe]
      have hMuPrimePos := hpos i μ' μ'.2
      rw [NNReal.coe_div, Real.coe_toNNReal _ hMuPrimePos.le, ← hInlOnWindow μ' (hUI i μ'.2)]
      exact hLocalLowerBound μ' μ'.2
    exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast h)
  rw [weightedIndicatorSum_of_mem hU.2.1 _ _ hi, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have hDiffEqMulMu : ((A m μ - C m μ : ℝ≥0) : ℝ) = windowProfileFamily p n A C ρ (Sum.inl ⟨m, hm⟩) μ * μ := by
    rw [hInlOnWindow μ hμ, div_mul_cancel₀ _ hμ0.ne']
  rw [hDiffEqMulMu]
  nlinarith [mul_nonneg (sub_nonneg.2 hw) hμ0.le]

omit [Fintype J] in
private theorem block_gram_approximation_bound {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (hDeltaNonneg10 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : isFineWindowPartition p δ' (windowProfileFamily p n A C ρ) U) (hA : IsDecreasingProfile n A) (hC : IsDecreasingProfile n C)
    (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    (hc : IsDecreasingProfile n c) :
    ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (ZeroEstimates.cut2 p (A m - C m)) ≤
      ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (weightedIndicatorSum2 U (cellSlope n U A C) m) +
        δ' * √(n * weightInner p (indicatorWeight (admissibleInterval p)) (indicatorWeight (admissibleInterval p))) * √(blockMinGram p n a a) := by
  classical
  obtain ⟨hpos, hUI, -⟩ := fineWindowPartition_props (A := A) (C := C) (n := n) hU
  have hSetEq10 : MeasurableSet (admissibleInterval p) := hU.2.2.1 ▸ MeasurableSet.iUnion hU.1
  obtain ⟨gBound, hBg⟩ := torusConjugate_window_bounded hDeltaNonneg10 hU
  obtain ⟨firstWeight, hBa⟩ := ha.2.1
  obtain ⟨aUpperBound, hBA⟩ := hA.2.1
  have hCutMeasurable : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (ZeroEstimates.cut2 p f) := fun hf => hf.indicator hSetEq10
  have hCutBound : ∀ {f : ℝ → ℝ≥0} {B : ℝ≥0}, (∀ μ, f μ ≤ B) → ∀ μ, ZeroEstimates.cut2 p f μ ≤ B :=
    fun hf μ => (Set.indicator_le_self _ _ μ).trans (hf μ)
  have hgm : Measurable (indicatorWeight (admissibleInterval p)) := measurable_real_toNNReal.indicator hSetEq10
  have hLogInnerNonneg : ∀ f g : ℝ → ℝ≥0, 0 ≤ weightInner p f g := fun f g =>
    integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hWindowPos : ∀ μ ∈ admissibleInterval p, 0 < μ := fun μ hμ => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    exact hpos i μ hi
  have hLogInnerDiffLe : ∀ m ∈ Finset.range n,
      weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (ZeroEstimates.cut2 p (A m - C m)) ≤
        weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (weightedIndicatorSum2 U (cellSlope n U A C) m) +
          δ' * (√(weightInner p (ZeroEstimates.cut2 p (a m)) (ZeroEstimates.cut2 p (a m))) * √(weightInner p (indicatorWeight (admissibleInterval p)) (indicatorWeight (admissibleInterval p)))) := by
    intro m hm'
    have hm := Finset.mem_range.1 hm'
    have hCutInfMeasurable : Measurable (ZeroEstimates.cut2 p (a m ⊓ c m)) := hCutMeasurable ((ha.1 m).inf (hc.1 m))
    have hCutInfBound : ∀ μ, ZeroEstimates.cut2 p (a m ⊓ c m) μ ≤ firstWeight := hCutBound fun μ => inf_le_left.trans (hBa m μ)
    have hCutDiffMeasurable : Measurable (ZeroEstimates.cut2 p (A m - C m)) := hCutMeasurable ((hA.1 m).sub (hC.1 m))
    have hCutDiffBound : ∀ μ, ZeroEstimates.cut2 p (A m - C m) μ ≤ aUpperBound := hCutBound fun μ => tsub_le_self.trans (hBA m μ)
    have hApproxMeasurable : Measurable (weightedIndicatorSum2 U (cellSlope n U A C) m) := measurable_weightedIndicatorSum hU.1 _ m
    have hApproxBound : ∀ μ, weightedIndicatorSum2 U (cellSlope n U A C) m μ ≤ aUpperBound := fun μ =>
      (weightedIndicatorSum_le_diff hU.2.1 hpos m μ).trans (tsub_le_self.trans (hBA m μ))
    have ham : Measurable (ZeroEstimates.cut2 p (a m)) := hCutMeasurable (ha.1 m)
    have hab : ∀ μ, ZeroEstimates.cut2 p (a m) μ ≤ firstWeight := hCutBound (hBa m)
    have hInfDiffIntegrable := integrable_mul_of_bounded (p := p) hCutInfMeasurable hCutDiffMeasurable hCutInfBound fun μ _ => hCutDiffBound μ
    have hInfApproxIntegrable := integrable_mul_of_bounded (p := p) hCutInfMeasurable hApproxMeasurable hCutInfBound fun μ _ => hApproxBound μ
    have hAGIntegrable := integrable_mul_of_bounded (p := p) ham hgm hab fun μ _ => hBg μ
    have key : ∫ μ, ((ZeroEstimates.cut2 p (a m ⊓ c m) μ : ℝ) * ZeroEstimates.cut2 p (A m - C m) μ -
        ZeroEstimates.cut2 p (a m ⊓ c m) μ * weightedIndicatorSum2 U (cellSlope n U A C) m μ) ∂logMeasure p ≤
        ∫ μ, δ' * ((ZeroEstimates.cut2 p (a m) μ : ℝ) * indicatorWeight (admissibleInterval p) μ) ∂logMeasure p := by
      refine integral_mono (hInfDiffIntegrable.sub hInfApproxIntegrable) (hAGIntegrable.const_mul δ') fun μ => ?_
      by_cases hμ : μ ∈ admissibleInterval p
      · have hg := slope_defect_le hU hAC hm hμ
        have hμ0 := hWindowPos μ hμ
        simp only [ZeroEstimates.cut2, indicatorWeight, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hμ0.le]
        have hFa : ((a m ⊓ c m) μ : ℝ) ≤ a m μ := by exact_mod_cast inf_le_left
        have hF0 : 0 ≤ ((a m ⊓ c m) μ : ℝ) := NNReal.coe_nonneg _
        calc ((a m ⊓ c m) μ : ℝ) * ((A m - C m) μ : ℝ≥0) - ((a m ⊓ c m) μ : ℝ) * weightedIndicatorSum2 U (cellSlope n U A C) m μ
            = ((a m ⊓ c m) μ : ℝ) * (((A m μ - C m μ : ℝ≥0) : ℝ) - weightedIndicatorSum2 U (cellSlope n U A C) m μ) := by
              rw [Pi.sub_apply]; ring
          _ ≤ ((a m ⊓ c m) μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_left hg hF0
          _ ≤ (a m μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_right hFa (by positivity)
          _ = δ' * ((a m μ : ℝ) * μ) := by ring
      · simp [ZeroEstimates.cut2, indicatorWeight, Set.indicator_of_notMem hμ]
    rw [integral_sub hInfDiffIntegrable hInfApproxIntegrable, integral_const_mul] at key
    have hWindowIntegralLe : ∫ μ, (ZeroEstimates.cut2 p (a m) μ : ℝ) * indicatorWeight (admissibleInterval p) μ ∂logMeasure p ≤
        √(weightInner p (ZeroEstimates.cut2 p (a m)) (ZeroEstimates.cut2 p (a m))) * √(weightInner p (indicatorWeight (admissibleInterval p)) (indicatorWeight (admissibleInterval p))) := by
      have := logMeasure_isFinite (p := p)
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (ZeroEstimates.cut2 p (a m) μ))
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (indicatorWeight (admissibleInterval p) μ))
        (MemLp.of_bound (μ := logMeasure p) ham.coe_nnreal_real.aestronglyMeasurable firstWeight
          (Filter.Eventually.of_forall fun μ => by simpa using hab μ))
        (MemLp.of_bound (μ := logMeasure p) hgm.coe_nnreal_real.aestronglyMeasurable gBound
          (Filter.Eventually.of_forall fun μ => by simpa using hBg μ))
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
      simpa [weightInner, _root_.sq] using h
    have hLogInnerSubLe : weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (ZeroEstimates.cut2 p (A m - C m)) -
        weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (weightedIndicatorSum2 U (cellSlope n U A C) m) ≤
        δ' * ∫ μ, (ZeroEstimates.cut2 p (a m) μ : ℝ) * indicatorWeight (admissibleInterval p) μ ∂logMeasure p := key
    nlinarith [mul_le_mul_of_nonneg_left hWindowIntegralLe hDeltaNonneg10]
  have hsum := Finset.sum_le_sum hLogInnerDiffLe
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  set G : ℕ → ℝ := fun m => weightInner p (ZeroEstimates.cut2 p (a m)) (ZeroEstimates.cut2 p (a m)) with hGEq2
  have hGNonneg : ∀ m, 0 ≤ G m := fun m => hLogInnerNonneg _ _
  have hGramEqSum : blockMinGram p n a a = ∑ m ∈ Finset.range n, G m := rfl
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun m => √(G m)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Real.sq_sqrt (hGNonneg _)] at cs
  have hs0 : 0 ≤ ∑ m ∈ Finset.range n, √(G m) := Finset.sum_nonneg fun m _ => Real.sqrt_nonneg _
  have hcs : ∑ m ∈ Finset.range n, √(G m) ≤ √(n : ℝ) * √(blockMinGram p n a a) := by
    rw [hGramEqSum, ← Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]
    calc ∑ m ∈ Finset.range n, √(G m) = √((∑ m ∈ Finset.range n, √(G m)) ^ 2) := (Real.sqrt_sq hs0).symm
      _ ≤ √((∑ m ∈ Finset.range n, G m) * n) := Real.sqrt_le_sqrt cs
  have hK0 : 0 ≤ √(weightInner p (indicatorWeight (admissibleInterval p)) (indicatorWeight (admissibleInterval p))) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have h2 := mul_le_mul_of_nonneg_right hcs hK0
  have h3 := mul_le_mul_of_nonneg_left h2 hDeltaNonneg10
  nlinarith

theorem cone_filtration_gram_ge (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsDecreasingProfile n A)
    (hC : IsDecreasingProfile n C) (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : Uniform2 (pair2 E₁ E₂))
    (upperWeights reduceMap ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsDecreasingProfile n (upperWeights j)) (hLowerWeights : ∀ j, IsDecreasingProfile n (reduceMap j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ admissibleInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hLowerAddRhoLeUpper : ∀ j m, ∀ μ ∈ admissibleInterval p, C m μ < A m μ → reduceMap j m μ + ρ j m μ ≤ upperWeights j m μ)
    (hRhoCases : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ admissibleInterval p, ρ j m μ ≤ t ∧ t ≤ upperWeights j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ admissibleInterval p, reduceMap j m μ ≤ upperWeights j m μ ∧ upperWeights j (m + 1) μ ≤ reduceMap j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), isFineWindowPartition p δ' (windowProfileFamily p n A C ρ) U →
      ∀ (a c : ℕ → ℝ → ℝ≥0), IsDecreasingProfile n a → IsDecreasingProfile n c → ∀ (v : OnePoint (ZMod p)) (L L' : SampleDomain → ZMod (p ^ n)),
        IsAdaptedProjectiveBasis E₁ E₂ v L L' →
        blockMinGram p n (a + c) C + ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (ZeroEstimates.cut2 p (A m - C m)) -
            δ * (√(blockMinGram p n a a) + √(blockMinGram p n c c)) ≤
          pairing2 (ProjectiveFiltration.constantLift _ (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L')) (partitionConeFiltration S n N' U A C E₁ E₂) := by
  classical
  set s : ℝ := √(n * weightInner p (indicatorWeight (admissibleInterval p)) (indicatorWeight (admissibleInterval p))) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨δ / (s + 1), by positivity, fun δ' hDeltaPrimePos hDeltaPrimeLe ι _ U hU a c ha hc v L L' hF => ?_⟩
  obtain ⟨hpos, hUI, -⟩ := fineWindowPartition_props (A := A) (C := C) (n := n) hU
  have h1 := partition_gram_ge S hW hN' hE hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc hF
  have h2 := cell_sum_decomposition (p := p) hA hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc
  have h3 := block_gram_approximation_bound hDeltaPrimePos.le hU hA hC hAC ha hc
  have h4 : δ' * s ≤ δ := by
    calc δ' * s ≤ δ / (s + 1) * s := mul_le_mul_of_nonneg_right hDeltaPrimeLe hs0
      _ = δ * (s / (s + 1)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hδ.le
      _ = δ := mul_one δ
  rw [← hs] at h3
  nlinarith [mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (blockMinGram p n a a)),
    mul_nonneg hδ.le (Real.sqrt_nonneg (blockMinGram p n c c))]

end ZeroEstimates.Cone.WindowPartition
