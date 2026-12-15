/- Reading edition
Computes logarithmic inner products of layered indicator profiles, verifies they are
decreasing, and bounds squared norms of shifted steps and fibre interpolations built from
them.
-/

module
public import P.AuxiliaryBounds.F.FibreInterpolationNormBound
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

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

theorem mem_window_bounds (hW : StandardWindowConventions) {μ : ℝ} (h : μ ∈ admissibleInterval p) : 1 < μ ∧ μ < p := by
  rw [hW.1 p] at h
  exact h

theorem torusConjugate_le_p (hW : StandardWindowConventions) {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) (μ : ℝ) : indicatorWeight U μ ≤ (p : ℝ≥0) := by
  unfold indicatorWeight
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    have := (mem_window_bounds hW (hUI hμ)).2
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [(mem_window_bounds hW (hUI hμ)).1])]
    exact_mod_cast this.le
  · rw [Set.indicator_of_notMem hμ]
    exact zero_le

theorem measurable_rampIndicator {U : Set ℝ} (hU : MeasurableSet U) : Measurable (indicatorWeight U) :=
  measurable_real_toNNReal.indicator hU

private theorem isDecreasingProfile_layer {n j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    IsDecreasingProfile n (prefixProfile j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold prefixProfile; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold prefixProfile; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold prefixProfile; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold prefixProfile; funext μ; simp [show ¬ m < j by omega]

theorem isDecreasingProfile_split_pair (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {n m : ℕ}
    (hm : m < n) (ε : ℝ≥0) (hε : ε ≤ 1) : IsDecreasingProfile n (complementaryLayerProfile U m ε) ∧ IsDecreasingProfile n (partialLayerProfile U m ε) := by
  have hg := measurable_rampIndicator hU
  have hb := torusConjugate_le_p hW hUI
  constructor
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold complementaryLayerProfile; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold complementaryLayerProfile; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le tsub_le_self).trans (hb μ)
      · exact zero_le
    · unfold complementaryLayerProfile; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
        exact mul_le_of_le_one_left zero_le tsub_le_self
    · unfold complementaryLayerProfile; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold partialLayerProfile; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold partialLayerProfile; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le hε).trans (hb μ)
      · exact zero_le
    · unfold partialLayerProfile; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
        exact mul_le_of_le_one_left zero_le hε
    · unfold partialLayerProfile; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

theorem cutOut_eq_self_of_supported {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ admissibleInterval p, γ μ = 0) : ZeroEstimates.cut2 p γ = γ := by
  funext μ
  unfold ZeroEstimates.cut2
  by_cases hμ : μ ∈ admissibleInterval p
  · rw [Set.indicator_of_mem hμ]
  · rw [Set.indicator_of_notMem hμ, h μ hμ]

theorem indicator_eq_zero_of_not_mem {U : Set ℝ} {μ : ℝ} (h : μ ∉ U) : indicatorWeight U μ = 0 := by
  unfold indicatorWeight
  exact Set.indicator_of_notMem h _

theorem logInner_smul_self (γ : ℝ → ℝ≥0) (c : ℝ≥0) : weightInner p (c • γ) (c • γ) = (c : ℝ) ^ 2 * weightInner p γ γ := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem logInner_zero : weightInner p 0 0 = 0 := by
  unfold weightInner
  simp

theorem sum_range_piecewise_eq {n m : ℕ} (hm : m < n) (A B : ℝ) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨r, rfl⟩ : ∃ r, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have h1 : ∑ x ∈ Finset.range m, (if x < m then A else if x = m then B else 0) = m * A := by
    rw [Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx)]
    simp
  have h2 : ∑ x ∈ Finset.range r, (if m + 1 + x < m then A else if m + 1 + x = m then B else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega), if_neg (by omega)]
  rw [h1, h2, if_neg (lt_irrefl m), if_pos rfl]
  ring

variable {U : Set ℝ} {m : ℕ} {ε : ℝ≥0}

theorem logInner_upper_split (hUI : U ⊆ admissibleInterval p) (i : ℕ) :
    weightInner p (ZeroEstimates.cut2 p (complementaryLayerProfile U m ε i)) (ZeroEstimates.cut2 p (complementaryLayerProfile U m ε i)) =
      (if i < m then 1 else if i = m then ((1 - ε : ℝ≥0) : ℝ) ^ 2 else 0) * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  have hWitness : ∀ μ ∉ admissibleInterval p, complementaryLayerProfile U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold complementaryLayerProfile; split_ifs <;> simp [indicator_eq_zero_of_not_mem this]
  rw [cutOut_eq_self_of_supported hWitness]
  unfold complementaryLayerProfile
  split_ifs
  · ring
  · rw [logInner_smul_self]
  · rw [logInner_zero]; ring

theorem logInner_lower_split (hUI : U ⊆ admissibleInterval p) (i : ℕ) :
    weightInner p (ZeroEstimates.cut2 p (partialLayerProfile U m ε i)) (ZeroEstimates.cut2 p (partialLayerProfile U m ε i)) =
      (if i < m then 1 else if i = m then (ε : ℝ) ^ 2 else 0) * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  have hWitness : ∀ μ ∉ admissibleInterval p, partialLayerProfile U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold partialLayerProfile; split_ifs <;> simp [indicator_eq_zero_of_not_mem this]
  rw [cutOut_eq_self_of_supported hWitness]
  unfold partialLayerProfile
  split_ifs
  · ring
  · rw [logInner_smul_self]
  · rw [logInner_zero]; ring

theorem lowerSplit_le_upperSplit (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) : partialLayerProfile U m ε i μ ≤ complementaryLayerProfile U m ε i μ := by
  unfold partialLayerProfile complementaryLayerProfile
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_left hε _
  · exact le_rfl

variable {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem normSq_smul_shiftedStep_split (hW : StandardWindowConventions) (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) (hm : m < n)
    (hε : ε ≤ 1 - ε) (hE : Uniform2 (pair2 E₁ E₂)) (k : ℝ≥0) (s : OnePoint (ZMod p)) :
    norm2 (k • pairedCone S n (complementaryLayerProfile U m ε) (partialLayerProfile U m ε) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * ((2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * weightInner p (indicatorWeight U) (indicatorWeight U)) := by
  have hEpsLe : ε ≤ 1 := hε.trans tsub_le_self
  obtain ⟨hb, he⟩ := isDecreasingProfile_split_pair hW hU hUI hm ε hEpsLe
  have hle : ∀ i, ∀ μ ∈ admissibleInterval p, partialLayerProfile U m ε i μ ≤ complementaryLayerProfile U m ε i μ := fun i μ _ => lowerSplit_le_upperSplit hε i μ
  rw [normOf_smul, mul_pow, ← inner_self, gram_projectiveForm_same S hb hb he he hle hle hE s]
  unfold blockMinGram
  simp_rw [logInner_upper_split hUI, logInner_lower_split hUI]
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_range_piecewise_eq hm, sum_range_piecewise_eq hm]
  ring

theorem limitDensity_zero (N : Finset (OnePoint (ZMod p))) : limitDensity N (fun _ => 0) = 0 :=
  le_antisymm ((limitDensity_le_sum N _).trans (by simp)) zero_le

theorem pointwise_layer_identity (hW : StandardWindowConventions) (hUI : U ⊆ admissibleInterval p) (hk : 3 ≤ N.card) (i : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) :
    (1 / 2) * (∑ _v ∈ N, ((prefixProfile (m + 1) (indicatorWeight U) i μ : ℝ) + (prefixProfile m (indicatorWeight U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (scaledNormalizedWeight N ((fun _ => prefixProfile (m + 1) (indicatorWeight U)) - fun _ => prefixProfile m (indicatorWeight U)) i μ : ℝ) ^ 2 =
    (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
      (indicatorWeight U μ : ℝ) ^ 2 := by
  have hμ1 := (mem_window_bounds hW hμ).1
  simp only [Finset.sum_const, nsmul_eq_mul]
  unfold scaledNormalizedWeight prefixProfile
  simp only [Pi.sub_apply]
  by_cases hU : μ ∈ U
  · have hg : indicatorWeight U μ = μ.toNNReal := by unfold indicatorWeight; exact Set.indicator_of_mem hU _
    have hpos : 0 < μ.toNNReal := Real.toNNReal_pos.mpr (by linarith)
    rcases lt_trichotomy i m with h | h |     h
    · rw [if_pos (by omega), if_pos h, if_pos h, tsub_self]
      simp only [zero_div, limitDensity_zero, mul_zero, NNReal.coe_zero]
      push_cast; ring
    · subst h
      rw [if_pos (by omega), if_neg (lt_irrefl i), if_neg (lt_irrefl i), if_pos rfl]
      simp only [Pi.zero_apply, tsub_zero,    NNReal.coe_zero, add_zero]
      rw [hg, div_self hpos.ne']
      have hds := (constant_weight_formula_le_one (N :=              N) (ω := 1) (by push_cast; linarith [show (3 : ℝ) ≤ N.card by exact_mod_cast hk]) le_rfl).1
      simp only [uniformLimitDensity] at hds
      push_cast at hds ⊢
      rw [hds]
      have : ((μ.toNNReal : ℝ)) = μ := Real.coe_toNNReal _ (by linarith)
      rw [this]
      ring
    · simp only [show ¬ i < m + 1 by omega,   show ¬ i < m by omega, show i ≠ m by omega, if_false]
      simp [limitDensity_zero]
  · have hg : indicatorWeight U μ = 0 := indicator_eq_zero_of_not_mem hU
    split_ifs <;> simp [hg, limitDensity_zero]

private theorem measurableSet_window2 (hW : StandardWindowConventions) : MeasurableSet (admissibleInterval p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem norm_fibreInterp_layer_le (hW : StandardWindowConventions) (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) s) ^ 2 ≤
      (m * (2 * (N.card : ℝ) ^ 2) + ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2) * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  have hb : IsDecreasingProfile n (prefixProfile (m + 1) (indicatorWeight U)) := isDecreasingProfile_layer hm (measurable_rampIndicator hU) (torusConjugate_le_p hW hUI)
  have he : IsDecreasingProfile n (prefixProfile m (indicatorWeight U)) := isDecreasingProfile_layer hm.le (measurable_rampIndicator hU) (torusConjugate_le_p hW hUI)
  have hca : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ admissibleInterval p, prefixProfile m (indicatorWeight U) i μ ≤ prefixProfile (m + 1) (indicatorWeight U) i μ := by
    intro _ i μ _
    unfold prefixProfile
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have key := norm_fibreInterp_shiftedStep_sq_le S (N := N) (a := fun _ => prefixProfile (m + 1) (indicatorWeight U)) (c := fun _ => prefixProfile m (indicatorWeight U))
    (fun _ => hb) (fun _ => he) hca hE (Z := fun _ : SampleDomain => ()) (FiniteProbability.indep_const_unit hE.1) (y := fun _ => 0)
    (fun _ _ => fun g _ => action_zero g) s
  have hIntSpec := measurableSet_window2 (p := p) hW
  have hint : ∀ i, ∫ μ in admissibleInterval p, ((1 / 2) * (∑ _v ∈ N, ((prefixProfile (m + 1) (indicatorWeight U) i μ : ℝ) + (prefixProfile m (indicatorWeight U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (scaledNormalizedWeight N ((fun _ => prefixProfile (m + 1) (indicatorWeight U)) - fun _ => prefixProfile m (indicatorWeight U)) i μ : ℝ) ^ 2) ∂logMeasure p =
      (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
        weightInner p (indicatorWeight U) (indicatorWeight U) := by
    intro i
    rw [setIntegral_congr_fun hIntSpec fun μ hμ => pointwise_layer_identity hW hUI hk i hμ, integral_const_mul]
    congr 1
    unfold weightInner
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun μ hμ => by
      rw [indicator_eq_zero_of_not_mem fun h => hμ (hUI h)]; simp]
    congr 1
    funext μ
    ring
  calc norm2 (fibreInterp p N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) s) ^ 2
      = norm2 (fibreInterp p N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v ⊞₂
          (fun _ => (0 : W.M.F)) v) s) ^ 2 := by simp only [box_zero]
    _ ≤ _ := key
    _ = _ := by
      simp only [ImportedGap.forty_sigma_le_two_hundred_sq]
      rw [Finset.sum_congr rfl fun i _ => hint i, ← Finset.sum_mul, sum_range_piecewise_eq hm]
      unfold norm2
      simp

end ZeroEstimates.Cone
