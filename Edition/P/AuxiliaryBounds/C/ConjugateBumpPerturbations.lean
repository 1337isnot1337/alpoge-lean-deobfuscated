/- Reading edition
Perturbs decreasing profiles by truncated multiples of a conjugate indicator, proving the
results remain decreasing and computing logarithmic inner products and squared distances
of the bumps.
-/

module
public import P.AuxiliaryBounds.A.AveragedFiltrationEstimates
public import P.AuxiliaryBounds.L.LocalPairingConeInequalities
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.F.FrameGramBoundsForLayeredDigits
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions
public import P.AuxiliaryBounds.N.NondegeneratePairToolkit

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.ConjugateBumpPerturbation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem torusConjugate_le (hW : StandardWindowConventions) {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) (μ : ℝ) : indicatorWeight U μ ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [indicatorWeight, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    simpa using h.2.le
  · simp [indicatorWeight, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
theorem decreasing_truncated_conj (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {j : ℕ}
    (hj : j ≤ n) : IsDecreasingProfile n (prefixProfile j (indicatorWeight U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold prefixProfile; split_ifs
    · exact measurable_real_toNNReal.indicator hU
    · exact measurable_const
  · unfold prefixProfile; split_ifs
    · exact torusConjugate_le hW hUI μ
    · exact zero_le
  · unfold prefixProfile; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold prefixProfile; rw [if_neg (by omega)]

omit [W.IsDense] in
theorem decreasing_upper_perturbed (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (ha : IsDecreasingProfile n a) (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hThetaMulLeDiff : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    IsDecreasingProfile n (fun i μ => a i μ - θ * prefixProfile (m + 1) (indicatorWeight U) i μ) := by
  have hb := decreasing_truncated_conj (n := n) hW hU hUI (j := m + 1) (by omega)
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [prefixProfile]
    by_cases hμ : μ ∈ U
    · have hg : indicatorWeight U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m + 1
      · rw [if_pos h1, if_pos (by omega : i < m + 1)]
        exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · by_cases h2 : i < m + 1
        · have hIndexEq10 : i = m := by omega
          subst hIndexEq10
          rw [if_neg h1, if_pos h2,   Pi.zero_apply, mul_zero, tsub_zero, hg]
          exact (hac i μ (hUI hμ)).2.trans
            (le_tsub_of_add_le_left   ((le_tsub_iff_right (hac i μ (hUI hμ)).1).mp (hThetaMulLeDiff μ hμ)))
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact ha.2.2.1 i μ
    · have hg : indicatorWeight U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact ha.2.2.1 i μ
  · funext μ
    simp [ha.2.2.2 i hi]

omit [W.IsDense] in
theorem decreasing_lower_perturbed (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (hc : IsDecreasingProfile n c) (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hThetaMulLeDiff : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    IsDecreasingProfile n (fun i μ => c i μ - θ * prefixProfile m (indicatorWeight U) i μ) := by
  have hb := decreasing_truncated_conj (n := n) hW hU hUI (j := m) (by omega)
  obtain ⟨B, hB⟩ := hc.2.1
  refine ⟨fun i => (hc.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [prefixProfile]
    by_cases hμ : μ ∈ U
    · have hg : indicatorWeight U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m
      · rw [if_pos h1, if_pos (by omega : i < m)]
        exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · by_cases h2 : i < m
        · have hIndexEq10 : i + 1 = m := by omega
          rw [if_neg h1, if_pos h2, Pi.zero_apply, mul_zero, tsub_zero, hg]
          have h3 := (hac m μ (hUI hμ)).1
          have h4 := (hac i μ (hUI hμ)).2
          rw [hIndexEq10] at h4
          have h5 : c m μ ≤ a m μ - θ     * μ.toNNReal :=
            le_tsub_of_add_le_left ((le_tsub_iff_right h3).mp (hThetaMulLeDiff μ hμ))
          rw [hIndexEq10]
          exact h5.trans (tsub_le_tsub_right h4 _)
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact hc.2.2.1 i μ
    · have hg : indicatorWeight U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact hc.2.2.1 i μ
  · funext μ
    simp [hc.2.2.2 i hi]

omit [W.IsDense] in
theorem cut_smul_conj_eq {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) (t : ℝ≥0) : ZeroEstimates.cut2 p (t • indicatorWeight U) = t • indicatorWeight U := by
  funext μ
  by_cases hμ : μ ∈ admissibleInterval p
  · simp [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
  · have hμU : μ ∉ U := fun h => hμ (hUI h)
    simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, indicatorWeight, Set.indicator_of_notMem hμU]

omit [W.IsDense] in
theorem pairing_cut_smul_conj {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) (t t' : ℝ≥0) :
    weightDistSq p (ZeroEstimates.cut2 p (t • indicatorWeight U)) (ZeroEstimates.cut2 p (t' • indicatorWeight U)) = ((t : ℝ) - t') ^ 2 * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  rw [cut_smul_conj_eq hUI, cut_smul_conj_eq hUI]
  unfold weightDistSq weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem distSq_upperBump_eq {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) :
    logDistanceSq2 p n (complementaryLayerProfile U m ε) (prefixProfile (m + 1) (indicatorWeight U)) = (ε : ℝ) ^ 2 * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  unfold logDistanceSq2
  rw [Finset.sum_eq_single m]
  · have h1 : complementaryLayerProfile U m ε m = (1 - ε) • indicatorWeight U := by simp [complementaryLayerProfile]
    have h2 : prefixProfile (m + 1) (indicatorWeight U) m = (1 : ℝ≥0) •  indicatorWeight U := by simp [prefixProfile]
    rw [h1, h2, pairing_cut_smul_conj hUI, NNReal.coe_sub hε]
    push_cast
    ring
  · intro i _ hi
    have h : complementaryLayerProfile U m ε i = prefixProfile (m + 1) (indicatorWeight U) i := by
      simp only [complementaryLayerProfile, prefixProfile]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold weightDistSq
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem distSq_lowerBump_eq {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n) (ε : ℝ≥0) :
    logDistanceSq2 p n (partialLayerProfile U m ε) (prefixProfile m (indicatorWeight U)) = (ε : ℝ) ^ 2 * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  unfold logDistanceSq2
  rw [Finset.sum_eq_single m]
  · have h1 : partialLayerProfile U m ε m = ε • indicatorWeight U := by simp [partialLayerProfile]
    have h2 : prefixProfile m (indicatorWeight U) m = (0 : ℝ≥0) •  indicatorWeight U := by simp [prefixProfile]
    rw [h1, h2, pairing_cut_smul_conj hUI]
    push_cast
    ring
  · intro i _ hi
    have h : partialLayerProfile U m ε i = prefixProfile m (indicatorWeight U) i := by
      simp only [partialLayerProfile, prefixProfile]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold weightDistSq
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem decreasing_upperBump (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ}
    (hm : m < n) (ε : ℝ≥0) : IsDecreasingProfile n (complementaryLayerProfile U m ε) := by
  have hg : Measurable (indicatorWeight U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, (1 - ε) * indicatorWeight U μ ≤ indicatorWeight U μ := fun μ =>
    (mul_le_mul_of_nonneg_right tsub_le_self zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold complementaryLayerProfile; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold complementaryLayerProfile; split_ifs
    · exact torusConjugate_le hW hUI μ
    · exact (hle μ).trans (torusConjugate_le hW hUI μ)
    · exact zero_le
  · unfold complementaryLayerProfile
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold complementaryLayerProfile; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem decreasing_lowerBump (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ}
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) : IsDecreasingProfile n (partialLayerProfile U m ε) := by
  have hg : Measurable (indicatorWeight U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, ε * indicatorWeight U μ ≤ indicatorWeight U μ := fun μ =>
    (mul_le_mul_of_nonneg_right hε zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold partialLayerProfile; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold partialLayerProfile; split_ifs
    · exact torusConjugate_le hW hUI μ
    · exact (hle μ).trans (torusConjugate_le hW hUI μ)
    · exact zero_le
  · unfold partialLayerProfile
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold partialLayerProfile; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem admissible_cut_of_bounded (hW : StandardWindowConventions) {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) :
    isAdmissibleWeight p (ZeroEstimates.cut2 p f) := by
  have hSetMeasurable : MeasurableSet (admissibleInterval p) := by rw [hW.1 p]; exact measurableSet_Ioo
  refine ⟨hf.indicator hSetMeasurable, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]; exact hB μ
  · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]; exact zero_le

omit [W.IsDense] in
theorem logInner_smul_right2 (f g : ℝ → ℝ≥0) (t : ℝ≥0) : weightInner p f (t • g) = t * weightInner p f g := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem logInner_zero_right (f : ℝ → ℝ≥0) : weightInner p f 0 = 0 := by
  unfold weightInner; simp

omit [W.IsDense] in
theorem cut_zero : ZeroEstimates.cut2 p 0 = 0 := by
  funext μ; simp [ZeroEstimates.cut2]

omit [W.IsDense] in
theorem logInner_comm (f g : ℝ → ℝ≥0) : weightInner p f g = weightInner p g f := by
  unfold weightInner; congr 1; funext μ; ring

omit [W.IsDense] in
theorem logInner_perturbed_sum_eq (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hThetaMulLeDiff : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) (i : ℕ) :
    weightInner p (ZeroEstimates.cut2 p ((fun μ => a i μ - θ * prefixProfile (m + 1) (indicatorWeight U) i μ) + fun μ => c i μ - θ * prefixProfile m (indicatorWeight U) i μ))
            (ZeroEstimates.cut2 p (prefixProfile m (indicatorWeight U) i)) +
      weightInner p (ZeroEstimates.cut2 p ((fun μ => a i μ - θ * prefixProfile (m + 1) (indicatorWeight U) i μ) ⊓ fun μ => c i μ - θ * prefixProfile m (indicatorWeight U) i μ))
        (ZeroEstimates.cut2 p (prefixProfile (m + 1) (indicatorWeight U) i - prefixProfile m (indicatorWeight U) i)) =
      weightInner p (ZeroEstimates.cut2 p (a i)) (ZeroEstimates.cut2 p (prefixProfile m (indicatorWeight U) i)) + weightInner p (ZeroEstimates.cut2 p (c i)) (ZeroEstimates.cut2 p (prefixProfile (m + 1) (indicatorWeight U) i)) -
        (if i < m then 2 * θ * weightInner p (indicatorWeight U) (indicatorWeight U) else 0) := by
  classical
  have hcg : ZeroEstimates.cut2 p (indicatorWeight U) = indicatorWeight U := by simpa using cut_smul_conj_eq hUI (1 : ℝ≥0)
  have hg0 : ∀ μ, μ ∉ U → indicatorWeight U μ = 0 := fun μ h => Set.indicator_of_notMem h _
  have hgU : ∀ μ, μ ∈ U → indicatorWeight U μ = μ.toNNReal := fun μ h => Set.indicator_of_mem h _
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have hIndicatorSpec : isAdmissibleWeight p (indicatorWeight U) := ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact torusConjugate_le hW hUI μ⟩⟩
  obtain ⟨boundA, hBoundA⟩ := ha.2.1
  obtain ⟨boundC, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have he : prefixProfile m (indicatorWeight U) i = indicatorWeight U := by simp [prefixProfile, h]
    have hb : prefixProfile (m + 1) (indicatorWeight U) i = indicatorWeight U := by simp [prefixProfile, show i < m + 1 by omega]
    rw [he, hb, tsub_self, cut_zero, logInner_zero_right,             add_zero, if_pos h, hcg]
    rw [logInner_comm _ (indicatorWeight U), logInner_comm _ (indicatorWeight U),    logInner_comm _ (indicatorWeight U)]
    have hsum : ZeroEstimates.cut2 p (a i) + ZeroEstimates.cut2 p (c i) =
        ZeroEstimates.cut2 p ((fun μ => a i μ - θ * indicatorWeight U μ) + fun μ => c i μ - θ * indicatorWeight U μ) + (2 * θ) • indicatorWeight U := by
      funext μ
      by_cases hμ : μ ∈ admissibleInterval p
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZeroEstimates.cut2, Set.indicator_of_mem hμ]
        have h1 : θ * indicatorWeight U μ ≤ a i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]; exact (hThetaMulLeDiff μ hμU).trans  (tsub_le_self.trans (hanti μ (by omega)))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        have h2 : θ * indicatorWeight U μ ≤ c i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]
            exact (hThetaMulLeDiff μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        rw [two_mul, add_mul, add_add_add_comm, tsub_add_cancel_of_le h1, tsub_add_cancel_of_le h2]
      · have hμU : μ ∉ U := fun h' => hμ (hUI h')
        simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, hg0 μ hμU]
    have hca : isAdmissibleWeight p (ZeroEstimates.cut2 p (a i)) := admissible_cut_of_bounded hW (ha.1 i) (hBoundA i)
    have hcc : isAdmissibleWeight p (ZeroEstimates.cut2 p (c i)) := admissible_cut_of_bounded hW (hc.1 i) (hBc i)
    have hX : isAdmissibleWeight p (ZeroEstimates.cut2 p ((fun μ => a i μ - θ * indicatorWeight U μ) + fun μ => c i μ - θ * indicatorWeight U μ)) :=
      admissible_cut_of_bounded hW (((ha.1 i).sub (measurable_const.mul    hIndicatorSpec.1)).add ((hc.1 i).sub (measurable_const.mul hIndicatorSpec.1)))
        (B := boundA + boundC) fun μ => add_le_add (tsub_le_self.trans (hBoundA i μ)) (tsub_le_self.trans (hBc i μ))
    have e1 := weightInner_add_right hca hcc hIndicatorSpec
    rw [hsum, weightInner_add_right hX (hIndicatorSpec.smul _) hIndicatorSpec, logInner_smul_right2] at e1
    push_cast at e1
    linarith
  · subst h
    have he : prefixProfile i (indicatorWeight U) i = 0 := by simp [prefixProfile]
    have hb : prefixProfile (i + 1) (indicatorWeight U) i = indicatorWeight U := by simp [prefixProfile]
    rw [he, hb, tsub_zero, cut_zero, logInner_zero_right, logInner_zero_right, zero_add, zero_add, if_neg (lt_irrefl i),
      sub_zero, hcg]
    congr 1
    funext μ
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [Pi.inf_apply, Pi.zero_apply, mul_zero, tsub_zero, ZeroEstimates.cut2, Set.indicator_of_mem hμ]
      apply min_eq_right
      by_cases hμU : μ ∈ U
      · rw [hgU μ hμU]
        exact le_tsub_of_add_le_left ((le_tsub_iff_right (hac i μ hμ).1).mp (hThetaMulLeDiff μ hμU))
      · rw [hg0 μ hμU, mul_zero, tsub_zero]; exact (hac i μ hμ).1
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
  · have he : prefixProfile m (indicatorWeight U) i = 0 := by simp [prefixProfile, show ¬ i < m by omega]
    have hb : prefixProfile (m + 1) (indicatorWeight U) i = 0 := by simp [prefixProfile, show ¬ i < m + 1 by omega]
    rw [he, hb, if_neg (by omega)]
    simp [cut_zero, logInner_zero_right]

end ZeroEstimates.Cone.ConjugateBumpPerturbation
