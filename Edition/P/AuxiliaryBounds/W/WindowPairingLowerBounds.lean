/- Reading edition
Bounds the local pairing below by block Gram, log inner product and window integral terms,
in one version from a uniform gap r between profiles and in another from a ratio θ.
-/

module
public import P.AuxiliaryBounds.C.ConePairingLowerBounds
public import P.AuxiliaryBounds.F.FrameGramBoundsForLayeredDigits
public import P.AuxiliaryBounds.W.WindowLayerExtractionAndPairing
public import P.AuxiliaryBounds.L.LayeredProfileShaveIdentities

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
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem pairing_lower_of_gap (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {lo hi : ℝ} (hlo : 0 < lo)
    (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂))
    {v : OnePoint (ZMod p)} (hWitness : v ∉ N) {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {r : ℝ≥0}
    (hr : (r : ℝ) ≤ hi) (hra : ∀ μ ∈ admissibleInterval p, r ≤ a (n - 1) μ) (hGapLe5 : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    blockMinGram p n (a + c) (prefixProfile m (indicatorWeight U)) + weightInner p (ZeroEstimates.cut2 p (c m)) (indicatorWeight U) +
        r * weightMass p (indicatorWeight U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L') (averagedProjectiveFiltration S n N U m E₁ E₂) := by
  classical
  have hNondeg := ConjugateBumpPerturbation.IsAdaptedProjectiveBasis.nondegenerate_pair_linear_forms hE hF
  have hL : Uniform2 L := Uniform2.of_pair_left hNondeg
  have hL' : Uniform2 L' := Uniform2.snd hNondeg
  have hi : Indep L L' := Uniform2.linear_independent_of_cover hNondeg
  have hβ := ConstantShave.constant_layers_decreasing n r
  have ha' := ConstantShave.shave_constant_decreasing ha r
  have hb := ConjugateBumpPerturbation.decreasing_truncated_conj (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := ConjugateBumpPerturbation.decreasing_truncated_conj (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ admissibleInterval p, prefixProfile m (indicatorWeight U) i μ ≤ prefixProfile (m + 1) (indicatorWeight U) i μ ∧
      prefixProfile (m + 1) (indicatorWeight U) (i + 1) μ ≤ prefixProfile m (indicatorWeight U) i μ := by
    intro i μ _
    simp only [prefixProfile]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hA : layeredDigitSum S n a L = layeredDigitSum S n (prefixProfile n (fun _ : ℝ => r)) L ⊞₂ layeredDigitSum S n (ConstantShave.hSquareMul n r a) L := by
    rw [← weighted_sum_add S hβ ha' hL]
    exact congrFun (layered_digit_sum_congr_on_window S fun i μ hμ => ConstantShave.eq_constant_layers_add_shave ha hra i μ hμ) L
  have hZeroAdmissible : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have fx := (S.generator_cone_flat_polar_and_fixed hL).2 _ (layered_digit_sum_mem_cone S hβ (E := L))
  have fx' := (S.generator_cone_flat_polar_and_fixed hL).2 _ (layered_digit_sum_mem_cone S ha' (E := L))
  have hFixed := (S.generator_cone_flat_polar_and_fixed hL).2 _ (layered_digit_sum_mem_cone S ha (E := L))
  have hFixedAlt := (S.generator_cone_flat_polar_and_fixed hL').2 _ (layered_digit_sum_mem_cone S hZeroAdmissible (E := L'))
  have hFixedC := (S.generator_cone_flat_polar_and_fixed hL').2 _ (layered_digit_sum_mem_cone S hc (E := L'))
  rw [hA] at hFixed
  have hRes := (indep_product_formulas hi fx.1 fx'.1 hFixed.1 fx.2 fx'.2 hFixedAlt.2 hFixedC.2).2.2
  rw [layered_digit_sum_zero S hL', box_zero, zero_box] at hRes
  have hsplit : layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L' = layeredDigitSum S n (prefixProfile n (fun _ : ℝ => r)) L ⊞₂
      (layeredDigitSum S n (ConstantShave.hSquareMul n r a) L ⊞₂ layeredDigitSum S n c L') := by
    rw [hA, hRes]
  have hApplied := ProjectiveFiltration.local_pairing_add_limit_le (ξ := averagedProjectiveFiltration S n N U m E₁ E₂) (s := embed2 (K := PrimeFieldClosure p) p v)
    (z := layeredDigitSum S n (prefixProfile n (fun _ : ℝ => r)) L) (z' := layeredDigitSum S n (ConstantShave.hSquareMul n r a) L ⊞₂ layeredDigitSum S n c L')
  have hBound := local_pairing_ge_weight_prefix S hW hU hUI hlo hUSubsetIcc hm hk hE hWitness hF (r := fun _ : ℝ => r) measurable_const
    ⟨r, fun _ => le_rfl⟩ (t := r) hr (fun _ _ => le_rfl)
  have hgen := avg_gram_le_gram_averaged S hW hU hUI hm hk hE (layeredDigitSum S n (ConstantShave.hSquareMul n r a) L ⊞₂ layeredDigitSum S n c L')
  have hCardNPos : 0 < N.card := by omega
  have hCardNCastPos : (0 : ℝ) < N.card := by exact_mod_cast hCardNPos
  have hsum : (N.card : ℝ) * (blockMinGram p n (ConstantShave.hSquareMul n r a + c) (prefixProfile m (indicatorWeight U)) +
      ∑ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (ConstantShave.hSquareMul n r a i ⊓ c i))
        (ZeroEstimates.cut2 p (prefixProfile (m + 1) (indicatorWeight U) i - prefixProfile m (indicatorWeight U) i))) ≤
      ∑ w ∈ N, pairing2 (layeredDigitSum S n (ConstantShave.hSquareMul n r a) L ⊞₂ layeredDigitSum S n c L')
        (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => pairing2 (layeredDigitSum S n (ConstantShave.hSquareMul n r a) L ⊞₂ layeredDigitSum S n c L')
        (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w)) _
      (fun w _ => frame_gram_lower_bound S ha' hc hb he hint hE hF w)
    rw [nsmul_eq_mul] at h
    exact h
  have hScaled := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hCardNCastPos).le
  rw [← mul_assoc, inv_mul_cancel₀ hCardNCastPos.ne', one_mul] at hScaled
  have hEstimate := ConstantShave.block_min_gram_shave_identity hW hU hUI ha hc hm hra hGapLe5
  rw [hsplit]
  linarith [hApplied, hBound, hgen, hScaled, hEstimate]


theorem pairing_lower_of_ratio (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {lo hi : ℝ} (hlo : 0 < lo)
    (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂))
    {v : OnePoint (ZMod p)} (hWitness : v ∉ N) {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (hThetaMulLeDiff : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    blockMinGram p n (a + c) (prefixProfile m (indicatorWeight U)) + weightInner p (ZeroEstimates.cut2 p (c m)) (indicatorWeight U) +
        θ * weightInner p (indicatorWeight U) (indicatorWeight U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L') (averagedProjectiveFiltration S n N U m E₁ E₂) := by
  rw [ConstantShave.block_min_gram_add_step hW hU hUI ha hc hm]
  exact local_pairing_ge_interlaced_prefixes S hW hU hUI hlo hUSubsetIcc hm hk hE hWitness hF ha hc hac hθ hThetaMulLeDiff


end ZeroEstimates.Cone.WindowPartition
