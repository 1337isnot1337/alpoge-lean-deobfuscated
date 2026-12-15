/- Reading edition
Bounds local projective pairings from below using logarithmic integrals for a bounded
weight and block Gram sums for two interlacing decreasing profiles.
-/

module
public import P.AuxiliaryBounds.A.AveragedFiltrationEstimates
public import P.AuxiliaryBounds.L.LocalPairingConeInequalities
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.F.FrameGramBoundsForLayeredDigits
public import P.AuxiliaryBounds.W.WindowLayerExtractionAndPairing
public import P.AuxiliaryBounds.L.LogInnerProductAndPairingLowerBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels
open ZeroEstimates.Cone.ConjugateBumpPerturbation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem local_pairing_ge_weight_prefix (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {lo hi : ℝ} (hlo : 0 < lo)
    (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂))
    {v : OnePoint (ZMod p)} (hWitness : v ∉ N) {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (hRBounded2 : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (hTLeROnU : ∀ μ ∈ U, t ≤ r μ) :
    m * weightInner p (ZeroEstimates.cut2 p r) (indicatorWeight U) + t * weightMass p (indicatorWeight U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (layeredDigitSum S n (prefixProfile n r) L) (averagedProjectiveFiltration S n N U m E₁ E₂) := by
  exact localPairing_lower_bound_window S hW hU hUI hlo hUSubsetIcc hm hk hE hWitness hF hr hRBounded2 ht hTLeROnU

theorem local_pairing_ge_interlaced_prefixes (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {lo hi : ℝ} (hlo : 0 < lo)
    (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂))
    {v : OnePoint (ZMod p)} (hWitness : v ∉ N) {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (hThetaMulLeDiff : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    blockMinGram p n a (prefixProfile m (indicatorWeight U)) + blockMinGram p n c (prefixProfile (m + 1) (indicatorWeight U)) +
        θ * weightInner p (indicatorWeight U) (indicatorWeight U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L') (averagedProjectiveFiltration S n N U m E₁ E₂) := by
  classical
  set ξ := averagedProjectiveFiltration S n N U m E₁ E₂ with hXiDef
  set κ := weightInner p (indicatorWeight U) (indicatorWeight U) with hKappa4
  set Φ := fun w => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w with hPhiDef
  set u := pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with huEq
  set shiftedSum := layeredDigitSum S n (fun i μ => a i μ - θ * prefixProfile (m + 1) (indicatorWeight U) i μ) L ⊞₂
    layeredDigitSum S n (fun i μ => c i μ - θ * prefixProfile m (indicatorWeight U) i μ) L' with hCombined
  set G := blockMinGram p n a (prefixProfile m (indicatorWeight U)) + blockMinGram p n c (prefixProfile (m + 1) (indicatorWeight U)) with hGEq2
  have hCardNPos : 0 < N.card := by omega
  have hCardNCastPos : (0 : ℝ) < N.card := by exact_mod_cast hCardNPos
  have hε0 : (0 : ℝ) < (N.card : ℝ)⁻¹ := inv_pos.mpr hCardNCastPos
  have hInvCardLe : (N.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hKappaNonneg : 0 ≤ κ := by
    rw [hKappa4]
    exact integral_nonneg fun μ => by positivity
  have hsplit := layeredDigitSum_extract_window S hW hU hUI hm hk hE hF ha hc hac hθ hThetaMulLeDiff
  have hCombined2 := ProjectiveFiltration.local_pairing_add_limit_le (ξ := ξ) (s := embed2 (K := PrimeFieldClosure p) p v) (z := θ • Φ v) (z' := shiftedSum)
  have hlip := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (ξ := ξ) (s := embed2 (K := PrimeFieldClosure p) p v) (z := θ • u) (z' := θ • Φ v)
  have hGap := scaled_norm_sq_le_pairing_off_support S hW hU hUI hm hk hE hWitness θ hθ
  have hgen := avg_gram_le_gram_averaged S hW hU hUI hm hk hE shiftedSum
  have hBase := norm_averaged_filtration_sq S hW hU hUI hm hk hE
  have hVBound := dist_window_combination_le S hW hU hUI hm hk hE v
  have hdist : dist (θ • u) (θ • Φ v) ≤ θ * (2 * (N.card : ℝ)⁻¹ * √κ) := by
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left hVBound θ.2
  have hsum : (N.card : ℝ) * (G - 2 * θ * m * κ) ≤ ∑ w ∈ N, pairing2 shiftedSum (Φ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => pairing2 shiftedSum (Φ w)) (G - 2 * θ * m * κ)
      (fun w hw => residual_pairing_at_distinct_point S hW hU hUI hm hk hE hF ha hc hac hθ hThetaMulLeDiff (fun h => hWitness (h ▸ hw)))
    simpa [nsmul_eq_mul] using h
  have hGramLower : G - 2 * θ * m * κ ≤ pairing2 (ProjectiveFiltration.constantLift _ shiftedSum) ξ := by
    have : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * (G - 2 * θ * m * κ)) ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, pairing2 shiftedSum (Φ w) :=
      mul_le_mul_of_nonneg_left hsum hε0.le
    rw [← mul_assoc, inv_mul_cancel₀ hCardNCastPos.ne', one_mul] at this
    exact this.trans hgen
  set r := norm2 ξ with hrDef2
  have hr0 : 0 ≤ r := dist_nonneg
  set s := √κ with hsDef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = κ := Real.sq_sqrt hKappaNonneg
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  set ε := (N.card : ℝ)⁻¹ with hEpsDef
  have hX : (2 * m + 1 - 2 * ε + 2 * ε ^ 2) ≤ ((n : ℝ) + ε) ^ 2 := by nlinarith
  have hr : r ≤ ((n : ℝ) + ε) * s := by
    have h2 : r ^ 2 ≤ (((n : ℝ) + ε) * s) ^ 2 := by
      rw [hBase, mul_pow, hss]
      exact mul_le_mul_of_nonneg_right hX hKappaNonneg
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq hr0, Real.sqrt_sq (mul_nonneg (by positivity) hs0)] at h3
  have hThetaNonneg : (0 : ℝ) ≤ θ := θ.2
  have hQuadBound : G + θ * κ * (1 - (2 * n + 2) * ε) ≤
      θ * r ^ 2 - θ * (2 * ε * s) * r + (G - 2 * θ * m * κ) := by
    rw [hBase]
    have key : (θ : ℝ) * (2 * ε * s) * (((n : ℝ) + ε) * s) = θ * κ * (2 * ε * n + 2 * ε ^ 2) := by
      rw [← hss]; ring
    have : θ * (2 * ε * s) * r ≤ θ * (2 * ε * s) * (((n : ℝ) + ε) * s) :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg hThetaNonneg (mul_nonneg (mul_nonneg (by norm_num) hε0.le) hs0))
    linarith [key, this]
  rw [hsplit]
  have hdr := mul_le_mul_of_nonneg_right hdist hr0
  linarith [hCombined2, hlip, hGap, hGramLower, hQuadBound, hdr]

end ZeroEstimates.Cone
