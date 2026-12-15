/- Reading edition
Establishes linearity and indicator identities for the logarithmic inner product and uses
them to lower bound a local pairing over a measurable window.
-/

module
public import P.AuxiliaryBounds.W.WindowLayerExtractionAndPairing
public import P.AuxiliaryBounds.C.ConeLayeredDigitSums
public import P.AuxiliaryBounds.L.LocalPairingLogIntegralLowerBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone.ConjugateBumpPerturbation ZeroEstimates.PairingAverages

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

private theorem zero_isDecreasingProfile : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem logInner_sub_smul_add {f x y : ℝ → ℝ≥0} (θ : ℝ≥0) (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hx : Measurable x) (hxb : ∃ B : ℝ≥0, ∀ μ, x μ ≤ B) (hy : Measurable y) (hyb : ∃ B : ℝ≥0, ∀ μ, y μ ≤ B)
    (hle : ∀ μ, θ * x μ ≤ f μ) :
    weightInner p (ZeroEstimates.cut2 p (f - θ • x)) (ZeroEstimates.cut2 p y) + θ * weightInner p (ZeroEstimates.cut2 p x) (ZeroEstimates.cut2 p y) =
      weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p y) := by
  have hd : Measurable (f - θ • x) := hf.sub (hx.const_smul θ)
  have hdb : ∃ B : ℝ≥0, ∀ μ, (f - θ • x) μ ≤ B := by
    obtain ⟨B, hB⟩ := hfb
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have hValuationDYLeOne := isDecreasingProfile_smul2 (p := p) (is_window_weight_cut_out (p := p) hd hdb).1 (is_window_weight_cut_out (p := p) hy hyb).1
  have hValuationXYLeOne := isDecreasingProfile_smul2 (p := p) (is_window_weight_cut_out (p := p) hx hxb).1 (is_window_weight_cut_out (p := p) hy hyb).1
  unfold weightInner
  rw [← integral_const_mul, ← integral_add hValuationDYLeOne (hValuationXYLeOne.const_mul _)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [NNReal.coe_sub (hle μ)]
    push_cast
    ring
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
private theorem logInner_indicator_torus {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) :
    weightInner p (ZeroEstimates.cut2 p (U.indicator 1)) (ZeroEstimates.cut2 p (indicatorWeight U)) = weightMass p (indicatorWeight U) := by
  unfold weightInner weightMass
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [ZeroEstimates.cut2, indicatorWeight, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [ZeroEstimates.cut2, indicatorWeight, Set.indicator_of_notMem hμ]


theorem localPairing_lower_bound_window (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {lo hi : ℝ} (hlo : 0 < lo)
    (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂))
    {v : OnePoint (ZMod p)} (hWitness : v ∉ N) {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (hRBounded2 : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (hTLeROnU : ∀ μ ∈ U, t ≤ r μ) :
    m * weightInner p (ZeroEstimates.cut2 p r) (indicatorWeight U) + t * weightMass p (indicatorWeight U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (layeredDigitSum S n (prefixProfile n r) L) (averagedProjectiveFiltration S n N U m E₁ E₂) := by
  classical
  have hJointEF := IsAdaptedProjectiveBasis.nondegenerate_pair_linear_forms hE hF
  have hL : Uniform2 L := Uniform2.of_pair_left hJointEF
  have hL' : Uniform2 L' := Uniform2.snd hJointEF
  have hgm : Measurable (indicatorWeight U) := (measurable_real_toNNReal).indicator hU
  have hgb : ∃ B : ℝ≥0, ∀ μ, indicatorWeight U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [indicatorWeight, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hUSubsetIcc hμ).2
    · simp [indicatorWeight, Set.indicator_of_notMem hμ]⟩
  have hIndicatorMeasurable : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hle : ∀ μ, t * U.indicator (1 : ℝ → ℝ≥0) μ ≤ r μ := fun μ => by
    by_cases hμ : μ ∈ U
    · simpa [hμ] using hTLeROnU μ hμ
    · simp [hμ]
  set d : ℝ → ℝ≥0 := r - t • U.indicator 1 with hdDef2
  have hdm : Measurable d := hr.sub (hIndicatorMeasurable.const_smul t)
  have hdb : ∃ B : ℝ≥0, ∀ μ, d μ ≤ B := by
    obtain ⟨B, hB⟩ := hRBounded2
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have hx := isDecreasingProfile_tower (n := n) hIndicatorMeasurable h1b
  have hxt : IsDecreasingProfile n (t • prefixProfile n (U.indicator (1 : ℝ → ℝ≥0))) := by
    obtain ⟨hm', ⟨B, hB⟩, hd', hz⟩ := hx
    refine ⟨fun i => (hm' i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd' i μ) zero_le
    · simp [hz i hi]
  have hd := isDecreasingProfile_tower (n := n) hdm hdb
  have hsplit : prefixProfile n r = t • prefixProfile n (U.indicator 1) + prefixProfile n d := by
    funext i μ
    simp only [prefixProfile, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp only [hdDef2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_tsub_cancel_of_le (hle μ)]
    · simp
  have hb := decreasing_truncated_conj (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := decreasing_truncated_conj (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ admissibleInterval p, prefixProfile m (indicatorWeight U) i μ ≤ prefixProfile (m + 1) (indicatorWeight U) i μ ∧
      prefixProfile (m + 1) (indicatorWeight U) (i + 1) μ ≤ prefixProfile m (indicatorWeight U) i μ := by
    intro i μ _
    simp only [prefixProfile]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hLogDiffLeForall : ∀ w, (m : ℝ) * (weightInner p (ZeroEstimates.cut2 p r) (indicatorWeight U) - t * weightMass p (indicatorWeight U)) ≤
      pairing2 (layeredDigitSum S n (prefixProfile n d) L)
        (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) := by
    intro w
    have h := frame_gram_lower_bound S hd zero_isDecreasingProfile hb he hint hE hF w
    rw [layered_digit_sum_zero S hL', box_zero, add_zero] at h
    have hz : ∀ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (prefixProfile n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i))
        (ZeroEstimates.cut2 p (prefixProfile (m + 1) (indicatorWeight U) i - prefixProfile m (indicatorWeight U) i)) = 0 := by
      intro i _
      have h0 : prefixProfile n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i = 0 := by
        funext μ
        simp
      rw [h0, cut_zero, logInner_comm, logInner_zero_right]
    rw [Finset.sum_eq_zero hz, add_zero] at h
    refine le_trans (le_of_eq ?_) h
    have hsub := logInner_sub_smul_add (p := p) t hr hRBounded2 hIndicatorMeasurable h1b hgm hgb hle
    rw [logInner_indicator_torus hUI, cut_torusConjugate hUI] at hsub
    unfold blockMinGram
    have hs : ∀ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (prefixProfile n d i)) (ZeroEstimates.cut2 p (prefixProfile m (indicatorWeight U) i)) =
        if i < m then weightInner p (ZeroEstimates.cut2 p d) (indicatorWeight U) else 0 := by
      intro i hi
      have hILtN : i < n := Finset.mem_range.1 hi
      simp only [prefixProfile, hILtN, ite_true]
      split_ifs
      · rw [cut_torusConjugate hUI]
      · rw [cut_zero, logInner_zero_right]
    rw [Finset.sum_congr rfl hs, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hf : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range, hdDef2]
    rw [← hsub]
    ring
  set ξ := averagedProjectiveFiltration S n N U m E₁ E₂ with hXiDef
  have hCardNPos : 0 < N.card := by omega
  have hCardNCastPos : (0 : ℝ) < N.card := by exact_mod_cast hCardNPos
  have hsum : (N.card : ℝ) * ((m : ℝ) * (weightInner p (ZeroEstimates.cut2 p r) (indicatorWeight U) - t * weightMass p (indicatorWeight U))) ≤
      ∑ w ∈ N, pairing2 (layeredDigitSum S n (prefixProfile n d) L)
        (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => pairing2 (layeredDigitSum S n (prefixProfile n d) L)
        (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w)) _ (fun w _ => hLogDiffLeForall w)
    simpa [nsmul_eq_mul] using h
  have hgen := avg_gram_le_gram_averaged S hW hU hUI hm hk hE (layeredDigitSum S n (prefixProfile n d) L)
  have hLogDiffLe : (m : ℝ) * (weightInner p (ZeroEstimates.cut2 p r) (indicatorWeight U) - t * weightMass p (indicatorWeight U)) ≤
      pairing2 (ProjectiveFiltration.constantLift _ (layeredDigitSum S n (prefixProfile n d) L)) ξ := by
    have h2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((m : ℝ) * (weightInner p (ZeroEstimates.cut2 p r) (indicatorWeight U) - t * weightMass p (indicatorWeight U)))) ≤
        (N.card : ℝ)⁻¹ * ∑ w ∈ N, pairing2 (layeredDigitSum S n (prefixProfile n d) L)
          (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) :=
      mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hCardNCastPos).le
    rw [← mul_assoc, inv_mul_cancel₀ hCardNCastPos.ne', one_mul] at h2
    exact h2.trans hgen
  have hFieldEstimate := ZeroEstimates.PairingAverages.localPairing_ge_logIntegral S hW hU hUI hlo hUSubsetIcc hm hk hE hWitness hF ht
  have hEmbeddingAux := ProjectiveFiltration.local_pairing_add_limit_le ξ (embed2 (K := PrimeFieldClosure p) p v) (t • layeredDigitSum S n (prefixProfile n (U.indicator 1)) L)
    (layeredDigitSum S n (prefixProfile n d) L)
  rw [hsplit, weighted_sum_add S hxt hd hL, layeredDigitSum_smul S hx t hL]
  nlinarith [hEmbeddingAux, hLogDiffLe, hFieldEstimate]

end ZeroEstimates.Cone
