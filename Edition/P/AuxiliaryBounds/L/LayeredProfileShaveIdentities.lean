/- Reading edition
Defines shaving a constant layer from a decreasing profile and proves additivity
identities for block Gram sums of log inner products against torus-conjugate layers,
separating the shaved constant contribution.
-/

module
public import P.AuxiliaryBounds.C.ConjugateBumpPerturbations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowPartition.ConstantShave
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace
open ZeroEstimates.Cone.ConjugateBumpPerturbation

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def hSquareMul (n : ℕ) (r : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => a i μ - prefixProfile n (fun _ : ℝ => r) i μ

theorem constant_layers_decreasing (n : ℕ) (r : ℝ≥0) : IsDecreasingProfile n (prefixProfile n (fun _ : ℝ => r)) := by
  refine ⟨fun i => ?_, ⟨r, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold prefixProfile; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold prefixProfile; split_ifs
    · exact le_rfl
    · exact zero_le
  · unfold prefixProfile; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold prefixProfile; rw [if_neg (by omega)]

theorem constant_layers_apply_of_lt {r : ℝ≥0} {i : ℕ} (hi : i < n) (μ : ℝ) : prefixProfile n (fun _ : ℝ => r) i μ = r := by
  simp only [prefixProfile, if_pos hi]

theorem shave_constant_decreasing (ha : IsDecreasingProfile n a) (r : ℝ≥0) : IsDecreasingProfile n (hSquareMul n r a) := by
  have hβ := constant_layers_decreasing n r
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (hβ.1 i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, fun i μ => ?_,
    fun i hi => ?_⟩
  · unfold hSquareMul
    by_cases h : i + 1 < n
    · rw [constant_layers_apply_of_lt h, constant_layers_apply_of_lt (by omega)]
      exact tsub_le_tsub_right (ha.2.2.1 i μ) r
    · rw [ha.2.2.2 (i + 1) (by omega), Pi.zero_apply, zero_tsub]
      exact zero_le
  · funext μ
    simp [hSquareMul, ha.2.2.2 i hi]

theorem eq_constant_layers_add_shave (ha : IsDecreasingProfile n a) {r : ℝ≥0} (hra : ∀ μ ∈ admissibleInterval p, r ≤ a (n - 1) μ) (i : ℕ) :
    ∀ μ ∈ admissibleInterval p, a i μ = (prefixProfile n (fun _ : ℝ => r) + hSquareMul n r a) i μ := by
  intro μ hμ
  have hanti : Antitone fun k => a k μ := antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  show a i μ = prefixProfile n (fun _ : ℝ => r) i μ + (a i μ - prefixProfile n (fun _ : ℝ => r) i μ)
  rw [add_tsub_cancel_of_le]
  by_cases h : i < n
  · rw [constant_layers_apply_of_lt h]
    exact (hra μ hμ).trans (hanti (by omega : i ≤ n - 1))
  · simp only [prefixProfile, if_neg h, Pi.zero_apply]
    exact zero_le

theorem admissible_torus_conjugate (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) :
    isAdmissibleWeight p (indicatorWeight U) :=
  ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact torusConjugate_le hW hUI μ⟩⟩

theorem log_inner_cut_out_add (hW : StandardWindowConventions) {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ, g μ ≤ B') {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) :
    weightInner p (ZeroEstimates.cut2 p (f + g)) γ = weightInner p (ZeroEstimates.cut2 p f) γ + weightInner p (ZeroEstimates.cut2 p g) γ := by
  have h : ZeroEstimates.cut2 p (f + g) = ZeroEstimates.cut2 p f + ZeroEstimates.cut2 p g := by
    funext μ
    by_cases hμ : μ ∈ admissibleInterval p
    · simp [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
  rw [h, logInner_comm (ZeroEstimates.cut2 p f + ZeroEstimates.cut2 p g) γ, weightInner_add_right (admissible_cut_of_bounded hW hf hfB) (admissible_cut_of_bounded hW hg hgB) hγ,
    logInner_comm γ (ZeroEstimates.cut2 p f), logInner_comm γ (ZeroEstimates.cut2 p g)]

theorem log_inner_layer_add_step (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) (ha : IsDecreasingProfile n a)
    (hc : IsDecreasingProfile n c) (m i : ℕ) :
    weightInner p (ZeroEstimates.cut2 p ((a + c) i)) (ZeroEstimates.cut2 p (prefixProfile m (indicatorWeight U) i)) +
            (if i = m then weightInner p (ZeroEstimates.cut2 p (c i)) (indicatorWeight U) else 0) =
      weightInner p (ZeroEstimates.cut2 p (a i)) (ZeroEstimates.cut2 p (prefixProfile m (indicatorWeight U) i)) +
        weightInner p (ZeroEstimates.cut2 p (c i)) (ZeroEstimates.cut2 p (prefixProfile (m + 1) (indicatorWeight U) i)) := by
  have hγ := admissible_torus_conjugate hW hU hUI
  have hcg : ZeroEstimates.cut2 p (indicatorWeight U) = indicatorWeight U := by simpa using cut_smul_conj_eq hUI (1 : ℝ≥0)
  obtain ⟨firstWeight, hBa⟩ := ha.2.1
  obtain ⟨GaloisTransferData, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · rw [show prefixProfile m (indicatorWeight U) i = indicatorWeight U by simp [prefixProfile, h],
      show prefixProfile (m + 1) (indicatorWeight U) i = indicatorWeight U by simp [prefixProfile, show i < m + 1 by omega], hcg, if_neg h.ne,
      add_zero, Pi.add_apply]
    exact log_inner_cut_out_add hW (ha.1 i) (hc.1 i) (hBa i) (hBc i) hγ
  · subst h
    rw [show prefixProfile i (indicatorWeight U) i = 0 by simp [prefixProfile], show prefixProfile (i + 1) (indicatorWeight U) i = indicatorWeight U by simp [prefixProfile],
      if_pos rfl, hcg, cut_zero]
    simp only [logInner_zero_right, zero_add]
  · rw [show prefixProfile m (indicatorWeight U) i = 0 by simp [prefixProfile, show ¬ i < m by omega],
      show prefixProfile (m + 1) (indicatorWeight U) i = 0 by simp [prefixProfile, show ¬ i < m + 1 by omega], if_neg h.ne', cut_zero]
    simp only [logInner_zero_right, add_zero]

theorem block_min_gram_add_step (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p)
    (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {m : ℕ} (hm : m < n) :
    blockMinGram p n (a + c) (prefixProfile m (indicatorWeight U)) + weightInner p (ZeroEstimates.cut2 p (c m)) (indicatorWeight U) =
      blockMinGram p n a (prefixProfile m (indicatorWeight U)) + blockMinGram p n c (prefixProfile (m + 1) (indicatorWeight U)) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => log_inner_layer_add_step hW hU hUI ha hc m i
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm)] at h
  unfold blockMinGram
  exact h

theorem log_inner_layer_shave_step (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) (ha : IsDecreasingProfile n a)
    (hc : IsDecreasingProfile n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ admissibleInterval p, r ≤ a (n - 1) μ)
    (hGapLe5 : ∀ μ ∈ U, c m μ + r ≤ a m μ) (i : ℕ) :
    weightInner p (ZeroEstimates.cut2 p ((a + c) i)) (ZeroEstimates.cut2 p (prefixProfile m (indicatorWeight U) i)) +
            (if i = m then weightInner p (ZeroEstimates.cut2 p (c i)) (indicatorWeight U) else 0) =
      (if i < m then weightInner p (ZeroEstimates.cut2 p (fun _ : ℝ => r)) (indicatorWeight U) else 0) +
        (weightInner p (ZeroEstimates.cut2 p ((hSquareMul n r a + c) i)) (ZeroEstimates.cut2 p (prefixProfile m (indicatorWeight U) i)) +
          weightInner p (ZeroEstimates.cut2 p (hSquareMul n r a i ⊓ c i))
            (ZeroEstimates.cut2 p (prefixProfile (m + 1) (indicatorWeight U) i - prefixProfile m (indicatorWeight U) i))) := by
  have hγ := admissible_torus_conjugate hW hU hUI
  have hcg : ZeroEstimates.cut2 p (indicatorWeight U) = indicatorWeight U := by simpa using cut_smul_conj_eq hUI (1 : ℝ≥0)
  have ha' := shave_constant_decreasing ha r
  obtain ⟨firstWeight, hBa⟩ := ha'.2.1
  obtain ⟨GaloisTransferData, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have hILtN : i < n := by omega
    rw [show prefixProfile m (indicatorWeight U) i = indicatorWeight U by simp [prefixProfile, h],
      show prefixProfile (m + 1) (indicatorWeight U) i = indicatorWeight U by simp [prefixProfile, show i < m + 1 by omega], tsub_self, cut_zero,
      if_neg h.ne, if_pos h]
    simp only [logInner_zero_right,         hcg, add_zero]
    have hsum : ZeroEstimates.cut2 p ((a + c) i) = ZeroEstimates.cut2 p ((fun _ : ℝ => r) + (hSquareMul n r a + c) i) := by
      funext μ
      by_cases hμ : μ ∈ admissibleInterval p
      · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.add_apply]
        rw [eq_constant_layers_add_shave             ha hra i μ hμ]
        simp only [Pi.add_apply, constant_layers_apply_of_lt hILtN, add_assoc]
      · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
    rw [hsum]
    exact log_inner_cut_out_add hW measurable_const ((ha'.1 i).add (hc.1 i)) (fun _ => le_rfl) (B' := firstWeight + GaloisTransferData)
      (fun μ => add_le_add (hBa i μ) (hBc i μ)) hγ
  · subst h
    rw [show prefixProfile i (indicatorWeight U) i = 0 by simp [prefixProfile], show prefixProfile (i + 1) (indicatorWeight U) i = indicatorWeight U by simp [prefixProfile],
      tsub_zero, if_pos rfl, if_neg (lt_irrefl i), hcg, cut_zero]
    simp only [logInner_zero_right, zero_add]
    unfold weightInner
    congr 1
    funext μ
    by_cases hμU : μ ∈ U
    · have hμ := hUI hμU
      have hle : c i μ ≤ hSquareMul n r a i μ := by
        unfold hSquareMul
        rw [constant_layers_apply_of_lt hm]
        exact le_tsub_of_add_le_right (hGapLe5 μ hμU)
      simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.inf_apply]
      rw [inf_eq_right.2 hle]
    · simp [indicatorWeight, Set.indicator_of_notMem hμU]
  · rw [show prefixProfile m (indicatorWeight U) i = 0 by simp [prefixProfile, show ¬ i < m by omega],
      show prefixProfile (m + 1) (indicatorWeight U) i = 0 by simp [prefixProfile, show ¬ i < m + 1 by omega], if_neg h.ne',
      if_neg (by omega : ¬ i < m), tsub_self, cut_zero]
    simp only [logInner_zero_right, add_zero]

theorem block_min_gram_shave_identity (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p)
    (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ admissibleInterval p, r ≤ a (n - 1) μ)
    (hGapLe5 : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    blockMinGram p n (a + c) (prefixProfile m (indicatorWeight U)) + weightInner p (ZeroEstimates.cut2 p (c m)) (indicatorWeight U) =
      m * weightInner p (ZeroEstimates.cut2 p (fun _ : ℝ => r)) (indicatorWeight U) +
        (blockMinGram p n (hSquareMul n r a + c) (prefixProfile m (indicatorWeight U)) +
          ∑ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (hSquareMul n r a i ⊓ c i))
            (ZeroEstimates.cut2 p (prefixProfile (m + 1) (indicatorWeight U) i - prefixProfile m (indicatorWeight U) i))) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => log_inner_layer_shave_step hW hU hUI ha hc hm hra hGapLe5 i
  have hs : ∑ i ∈ Finset.range n, (if i < m then weightInner p (ZeroEstimates.cut2 p (fun _ : ℝ => r)) (indicatorWeight U) else 0) =
      m * weightInner p (ZeroEstimates.cut2 p (fun _ : ℝ => r)) (indicatorWeight U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm), hs] at h
  unfold blockMinGram
  exact h

end ZeroEstimates.Cone.WindowPartition.ConstantShave
