/- Reading edition
Combines four scaled rational approximations to partition and index elements, obtaining
error at most S⁻⁸ outside exceptional prime weight S⁻⁹ under the field growth assumptions.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.F.FieldRationalNearPartitions
public import P.AuxiliaryBounds.W.WeightedPrimeRationalSumApproximation
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem reduction_smul2 (w : Setup2 L) (P : Nat.Primes) (c : ℝ≥0) (y : w.W.M.F) :
    w.reduce2 P (c • y) = c • w.reduce2 P y := by
  unfold Setup2.reduce2
  split_ifs with hP
  · exact ReductionData6.reduce_smul _ c y
  · simp

private theorem growth_square_bounds {S G : ℝ} (hS : 100 ≤ S) (hG : S ^ 9 ≤ G) :
    1 ≤ G ∧ 1000 * S ^ 3 ≤ G ^ 2 ∧ 2 * S ^ 3 ≤ G ^ 2 ∧ 3 * G + 4 * 10 ^ 5 * S ^ 5 ≤ G ^ 2 := by
  have hS1 : 1 ≤ S := by linarith
  have hSFifthLeNinth : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have hSCubeLeNinth : S ^ 3 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have hMillionLeSCube : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢
    linarith
  have hOneLeG15 : 1 ≤ G := by linarith
  have hMillionMulGLeGSq : 10 ^ 6 * G ≤ G ^ 2 := by nlinarith
  refine ⟨hOneLeG15, by linarith, by linarith, by linarith⟩

private theorem scaled_approximation_bounds {S c : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 10)) ∧ S * (20 * S * (1 + Real.log (S / S⁻¹ ^ 10))) ≤ 240 * S ^ 3 ∧
      0 ≤ c * (S + 1) ∧ S * (c * (S + 1)) ≤ 2 * c * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have he : S / S⁻¹ ^ 10 = S ^ 11 := by field_simp
  have hl : Real.log (S / S⁻¹ ^ 10) = 11 * Real.log S := by rw [he, Real.log_pow]; norm_num
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hLogSLeS : Real.log S ≤ S := by linarith [Real.log_le_sub_one_of_pos hS0]
  rw [hl]
  have hSLeSq : S ≤ S ^ 2 := by nlinarith
  refine ⟨by positivity, ?_, by positivity, by nlinarith [mul_le_mul_of_nonneg_left hSLeSq hc0]⟩
  have : 1 + 11 * Real.log S ≤ 12 * S := by linarith
  have hTwentyMulSSNonneg : 0 ≤ 20 * S * S := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hTwentyMulSSNonneg]

private theorem isRat_smul_and_reduction_dist_le (w : Setup2 L) {a : w.W.M.F} {R denBound S δ : ℝ} (ha : w.IsRat a R denBound) (hR : 0 ≤ R)
    (hDenNonneg : 0 ≤ denBound) {v : ∀ P : Nat.Primes, (w.A.res P).M.F} (hWitness : ∀ P ∈ w.SubFamily, dist (w.reduce2 P a) (v P) ≤ δ)
    {c : ℝ≥0} (hc : (c : ℝ) ≤ S) :
    w.IsRat (c • a) (S * R) (S * denBound) ∧ ∀ P ∈ w.SubFamily, dist (w.reduce2 P (c • a)) (c • v P) ≤ S * δ := by
  refine ⟨(ha.smul c).mono (mul_le_mul_of_nonneg_right hc hR) (mul_le_mul_of_nonneg_right hc hDenNonneg),
    fun P hP => ?_⟩
  rw [reduction_smul2, MetricCone.dist_smul_smul]
  exact mul_le_mul hc (hWitness P hP) dist_nonneg ((NNReal.coe_nonneg c).trans hc)

private theorem exists_rat_box_approx (w : Setup2 L) (ω : PrimeWeights2) (hω : w.Support2 ω) {Q δ : ℝ} (hQ : 100 ≤ Q) (hConstLe9 : w.supportedSet ≤ Q)
    (hδ : 1 / Q ≤ δ) (hδ₁ : δ ≤ 1) (hΛ : Q ^ 10 ≤ ω.Λ) {c b : w.W.M.F} {heightC radiusBound GaloisTransferData bDen : ℝ} (hCNumLe : heightC ≤ Q)
    (hRb : radiusBound ≤ Q) (hBc : GaloisTransferData ≤ Q) (hBDenLe : bDen ≤ Q) (hc : w.IsRat c heightC GaloisTransferData) (hb : w.IsRat b radiusBound bDen)
    {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.ForMostGoodPrimes ε fun P => dist (w.reduce2 P c) (t P) ≤ e) (hbu : ∀ P ∈ w.SubFamily, dist (w.reduce2 P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' (heightC + radiusBound + δ) (GaloisTransferData + bDen + 10 * w.supportedSet * (heightC + radiusBound + 1) * Real.log Q) ∧
      ω.ForMostGoodPrimes (ε + δ) fun P => dist (w.reduce2 P c') (t P ⊞₂ u P) ≤ e + e' + δ := by
  obtain ⟨c', hc', -, hm⟩ := exists_rat_box_sum_approx w ω hω hQ hConstLe9 hδ hδ₁ hCNumLe hRb hBc hBDenLe hΛ hc hb
  refine ⟨c', hc', PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hct hm) le_rfl fun P hP h => ?_⟩
  obtain ⟨h1, h2, -⟩ := h
  have h3 := dist_box_eq_of_compatible (w.reduce2 P c) (w.reduce2 P b) (t P) (u P)
  have h4 := dist_triangle (w.reduce2 P c') (w.reduce2 P c ⊞₂ w.reduce2 P b) (t P ⊞₂ u P)
  linarith [hbu P (hω hP)]

private theorem radius_and_height_step_bounds {S L δ B R H k c : ℝ} (hS : 100 ≤ S) (hLPos11 : 0 ≤ L) (hL : L ≤ 2 * S) (hδ : δ ≤ 1)
    (hKLeThree : k ≤ 3) (hc0 : 0 ≤ c) (hR : R ≤ (1 + 250 * k) * S ^ 3) (hH : H ≤ B + k * (10 ^ 5 * c) * S ^ 4) :
    R + 240 * S ^ 3 + δ ≤ (1 + 250 * (k + 1)) * S ^ 3 ∧
      H + 2 * c * S ^ 2 + 10 * c * (R + 240 * S ^ 3 + 1) * L ≤ B + (k + 1) * (10 ^ 5 * c) * S ^ 4 := by
  have hOneLeSCube : 1 ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have hk' := mul_le_mul_of_nonneg_right hKLeThree (by positivity : (0 : ℝ) ≤ S ^ 3)
  have hX : R + 240 * S ^ 3 + 1 ≤ 992 * S ^ 3 := by nlinarith
  have hSumMulLLe : (R + 240 * S ^ 3 + 1) * L ≤ 992 * S ^ 3 * (2 * S) :=
    (mul_le_mul_of_nonneg_right hX hLPos11).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have hPowerLowerBound : 10 * c * ((R + 240 * S ^ 3 + 1) * L) ≤ 10 * c * (992 * S ^ 3 * (2 * S)) :=
    mul_le_mul_of_nonneg_left hSumMulLLe (by positivity)
  have hSumLeScaledSFourth : 2 * S ^ 2 + 10 * (992 * S ^ 3 * (2 * S)) ≤ 10 ^ 5 * S ^ 4 := by
    have : S ^ 3 * S = S ^ 4 := by ring
    have hSSqLeFourth : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hcp := mul_le_mul_of_nonneg_left hSumLeScaledSFourth hc0
  have e1 : 10 * c * (R + 240 * S ^ 3 + 1) * L = 10 * c * ((R + 240 * S ^ 3 + 1) * L) := by ring
  rw [e1]
  nlinarith

private theorem exists_rat_box_approx_step (w : Setup2 L) (ω : PrimeWeights2) (hω : w.Support2 ω) {S G B k : ℝ} (hS : 100 ≤ S)
    (hCLeS4 : w.supportedSet ≤ S) (hSNineLeG : S ^ 9 ≤ G) (hB : B ≤ 3 * G) (hLogBound28 : Real.log G ≤ S) (hΛ : G ^ 1000 ≤ ω.Λ)
    (hKLeThree : k ≤ 3) {c b : w.W.M.F}
    (hc : w.IsRat c ((1 + 250 * k) * S ^ 3) (B + k * (10 ^ 5 * w.supportedSet) * S ^ 4))
    (hb : w.IsRat b (240 * S ^ 3) (2 * w.supportedSet * S ^ 2)) {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.ForMostGoodPrimes ε fun P => dist (w.reduce2 P c) (t P) ≤ e) (hbu : ∀ P ∈ w.SubFamily, dist (w.reduce2 P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' ((1 + 250 * (k + 1)) * S ^ 3) (B + (k + 1) * (10 ^ 5 * w.supportedSet) * S ^ 4) ∧
      ω.ForMostGoodPrimes (ε + S⁻¹ ^ 10) fun P => dist (w.reduce2 P c') (t P ⊞₂ u P) ≤ e + e' + S⁻¹ ^ 10 := by
  obtain ⟨hOneLeG15, hGSecondBound, hGAuxBound, hLeG⟩ := growth_square_bounds hS hSNineLeG
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc0 : 0 ≤ w.supportedSet := by have := w.reduction8.hundred; linarith
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have hOneLeSCube : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
  have hQ : 100 ≤ G ^ 2 := by linarith
  have hSLeCube : S ≤ S ^ 3 := le_self_pow₀ hS1 (by norm_num)
  have hConstLe9 : w.supportedSet ≤ G ^ 2 := by linarith
  have hOneDivGSqLeInvSTenth : 1 / G ^ 2 ≤ S⁻¹ ^ 10 := by
    have hPowerLowerBound : S ^ 10 ≤ G ^ 2 := by
      calc S ^ 10 = (S ^ 5) ^ 2 := by ring
        _ ≤ G ^ 2 := pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 9)).trans hSNineLeG) 2
    rw [inv_pow, one_div]
    exact inv_anti₀ (by positivity) hPowerLowerBound
  have hGSqPowTenLeLambda : (G ^ 2) ^ 10 ≤ ω.Λ := by
    calc (G ^ 2) ^ 10 = G ^ 20 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ hOneLeG15 (by norm_num)
      _ ≤ ω.Λ := hΛ
  have hLPos11 : 0 ≤ Real.log (G ^ 2) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have hSCubeNonneg : (0 : ℝ) ≤ S ^ 3 := by positivity
  have hSFourthNonneg : (0 : ℝ) ≤ S ^ 4 := by positivity
  have hSPowFour : w.supportedSet * S ^ 4 ≤ S ^ 5 := by
    have : S ^ 5 = S * S ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hCLeS4 hSFourthNonneg
  have hScaledFourthLeOrNonpos : k * (10 ^ 5 * w.supportedSet) * S ^ 4 ≤ 3 * 10 ^ 5 * S ^ 5 ∨ k * (10 ^ 5 * w.supportedSet) * S ^ 4 ≤ 0 := by
    rcases le_or_gt 0 k with hk | hk
    · left
      have h1 : k * (w.supportedSet * S ^ 4) ≤ 3 * S ^ 5 :=
        (mul_le_mul_of_nonneg_left hSPowFour hk).trans (mul_le_mul_of_nonneg_right hKLeThree (by positivity))
      nlinarith
    · right
      have : 0 ≤ 10 ^ 5 * w.supportedSet * S ^ 4 := by positivity
      nlinarith
  have hCNumLe : (1 + 250 * k) * S ^ 3 ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hKLeThree hSCubeNonneg]
  have hBc : B + k * (10 ^ 5 * w.supportedSet) * S ^ 4 ≤ G ^ 2 := by
    have h5 : 0 ≤ S ^ 5 := by positivity
    rcases hScaledFourthLeOrNonpos with h | h <;> nlinarith
  have hBDenLe : 2 * w.supportedSet * S ^ 2 ≤ G ^ 2 := by
    have : w.supportedSet * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hCLeS4 (by positivity)
    have e : S * S ^ 2 = S ^ 3 := by ring
    linarith
  obtain ⟨c', hc', hm⟩ :=
    exists_rat_box_approx w ω hω hQ hConstLe9 hOneDivGSqLeInvSTenth hδ1 hGSqPowTenLeLambda hCNumLe (by linarith) hBc hBDenLe hc hb hct hbu
  obtain ⟨h1, h2⟩ := radius_and_height_step_bounds (B := B) (c := w.supportedSet) hS hLPos11 hL hδ1 hKLeThree hc0 le_rfl le_rfl
  refine ⟨c', hc'.mono h1 ?_, hm⟩
  linarith

private theorem radius_height_and_error_bounds {S c : ℝ} (hS : 100 ≤ S) (hCLeS4 : c ≤ S) :
    1001 * S ^ 3 ≤ S ^ 7 ∧ 4 * (10 ^ 5 * c) * S ^ 4 ≤ S ^ 30 ∧ 4 * S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * (S * S⁻¹ ^ 10 + S⁻¹ ^ 10) ≤ S⁻¹ ^ 8 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  have h4 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
    have : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    nlinarith
  have h5 : (10 : ℝ) ^ 10 ≤ S ^ 5 := by
    have : S ^ 5 = S ^ 4 * S := by ring
    nlinarith
  have hSFifthLeTwentyFifth : S ^ 5 ≤ S ^ 25 := pow_le_pow_right₀ hS1 (by norm_num)
  have hu0 : 0 < S⁻¹ := by positivity
  have hu : S⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hSMulInvEqOne : S * S⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hInvSEighthNonneg : 0 ≤ S⁻¹ ^ 8 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 3)]
  · have hSPowFour : c * S ^ 4 ≤ S * S ^ 4 := mul_le_mul_of_nonneg_right hCLeS4 (by positivity)
    have hSMulFourthEqFifth : S * S ^ 4 = S ^ 5 := by ring
    have : S ^ 30 = S ^ 5 * S ^ 25 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 5)]
  · have : S⁻¹ ^ 10 = S⁻¹ ^ 9 * S⁻¹ := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S⁻¹ ^ 9)]
  · have e1 : S * S⁻¹ ^ 10 = S⁻¹ ^ 8 * S⁻¹ := by
      calc S * S⁻¹ ^ 10 = (S * S⁻¹) * (S⁻¹ ^ 8 * S⁻¹) := by ring
        _ = S⁻¹ ^ 8 * S⁻¹ := by rw [hSMulInvEqOne, one_mul]
    have e2 : S⁻¹ ^ 10 = S⁻¹ ^ 8 * (S⁻¹ * S⁻¹) := by ring
    rw [e1, e2]
    have : S⁻¹ * S⁻¹ ≤ S⁻¹ := by nlinarith
    nlinarith

theorem Setup2.exists_rat_four_term_approx (w : Setup2 L) {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {y₀ : w.W.M.F}
    {B : ℝ} (hy₀ : w.IsRat y₀ (S ^ 3) B) (hB : B ≤ 3 * G) {Γ Γ' : Type} {Z : SampleDomain → Γ} {X' : SampleDomain → Γ'}
    (hDataZ : Loc Z) (hX' : Loc X') (hHZLe : H Z ≤ S ^ 2) (hHXLe : H X' ≤ S ^ 2) {I I' : Finset CoordSlot}
    (hI : H (restrictTo I) ≤ S ^ 2) (hI' : H (restrictTo I') ≤ S ^ 2) {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hT : (T : ℝ) ≤ S) :
    ∃ y, w.IsRat y (S ^ 7) (B + S ^ 30) ∧ ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P =>
      dist (w.reduce2 P y) ((((w.reduce2 P y₀ ⊞₂ θ • partitionValue (w.A.res P) X') ⊞₂ T • partitionValue (w.A.res P) Z) ⊞₂
        T • indexElement (w.A.res P) I) ⊞₂ θ • indexElement (w.A.res P) I') ≤ S⁻¹ ^ 8 := by
  obtain ⟨⟨hS, hSLeG, hLogLe, hΛ⟩, hω, hTen⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hHundredLeC := w.reduction8.hundred
  have hc0 : 0 ≤ w.supportedSet := by linarith
  have hCLeS4 : w.supportedSet ≤ S := (le_self_pow₀ (by linarith) (by norm_num)).trans hTen
  have hSNineLeG : S ^ 9 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans hSLeG
  obtain ⟨hr0, hr, hHNonneg, hh⟩ := scaled_approximation_bounds hS hc0
  have hInvSTenthPos : 0 < S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have hn : ∀ J : Finset CoordSlot, H (restrictTo J) ≤ S ^ 2 → norm2 (indexElement w.W J) ≤ S := fun J hHeightJLe => by
    have h := (indexElement_moments_and_norm_sq (W := w.W) J).2
    nlinarith [normOf_nonneg (indexElement w.W J)]
  obtain ⟨a1, haFirstBound, -, hv1⟩ := exists_rat_near_partition w hX' hS1 hInvSTenthPos hδ1 hHXLe
  obtain ⟨a2, haSecondBound, -, hSecondValueSpec⟩ := exists_rat_near_partition w hDataZ hS1 hInvSTenthPos hδ1 hHZLe
  obtain ⟨a3, haIBound, -, hIValueSpec⟩ := exists_rat_near_index w I hS1 hInvSTenthPos hδ1 (hn I hI)
  obtain ⟨aIPrime, ha4, -, hIPrimeValueSpec⟩ := exists_rat_near_index w I' hS1 hInvSTenthPos hδ1 (hn I' hI')
  obtain ⟨hb1, hFirstProduct⟩ := isRat_smul_and_reduction_dist_le w haFirstBound hr0 hHNonneg hv1 hθ
  obtain ⟨hb2, hSecondProduct⟩ := isRat_smul_and_reduction_dist_le w haSecondBound hr0 hHNonneg hSecondValueSpec hT
  obtain ⟨hBIBound, hIProduct⟩ := isRat_smul_and_reduction_dist_le w haIBound hr0 hHNonneg hIValueSpec hT
  obtain ⟨hBIPrimeBound, hIPrimeProduct⟩ := isRat_smul_and_reduction_dist_le w ha4 hr0 hHNonneg hIPrimeValueSpec hθ
  have hy : w.IsRat y₀ ((1 + 250 * 0) * S ^ 3) (B + 0 * (10 ^ 5 * w.supportedSet) * S ^ 4) :=
    hy₀.mono (by norm_num) (by norm_num)
  have m0 : ω.ForMostGoodPrimes 0 fun P => dist (w.reduce2 P y₀) (w.reduce2 P y₀) ≤ 0 :=
    PrimeWeights2.forMostGoodPrimes_zero_of_forall ω fun P _ => by simp
  obtain ⟨c1, hc1, m1⟩ := exists_rat_box_approx_step w ω hω hS hCLeS4 hSNineLeG hB hLogLe hΛ (by norm_num) hy (hb1.mono hr hh) m0 hFirstProduct
  obtain ⟨c2, hcSecondBound, hSecondMul⟩ :=
    exists_rat_box_approx_step w ω hω hS hCLeS4 hSNineLeG hB hLogLe hΛ (by norm_num) hc1 (hb2.mono hr hh) m1 hSecondProduct
  obtain ⟨cThird, hc3, hThirdMul⟩ :=
    exists_rat_box_approx_step w ω hω hS hCLeS4 hSNineLeG hB hLogLe hΛ (by norm_num) hcSecondBound (hBIBound.mono hr hh) hSecondMul hIProduct
  obtain ⟨cFourth, hcFourthBound, hFourthMul⟩ :=
    exists_rat_box_approx_step w ω hω hS hCLeS4 hSNineLeG hB hLogLe hΛ (by norm_num) hc3 (hBIPrimeBound.mono hr hh) hThirdMul hIPrimeProduct
  obtain ⟨f1, f2, hFirstFactorSpec, hSecondFactorSpec⟩ := radius_height_and_error_bounds hS hCLeS4
  refine ⟨cFourth, hcFourthBound.mono (by norm_num; linarith) (by norm_num; linarith), ?_⟩
  exact PrimeWeights2.ForMostGoodPrimes.mono ω hFourthMul (by linarith) fun P _ h => h.trans (by linarith)

end ZeroEstimates.Field.Quantitative2
