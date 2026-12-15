/- Reading edition
Iterates rational approximation of box sums to add two scaled partition elements and two
scaled index elements while controlling complexity and reduction errors at most good
primes.
-/

module
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions
public import P.AuxiliaryBounds.R.RationalNearPartitions
public import P.AuxiliaryBounds.D.DegreeControlledRationalBoxSums
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem radius_height_le_growth_sq {S G : ℝ} (hS : 100 ≤ S) (hG : S ^ 9 ≤ G) :
    1 ≤ G ∧ 1000 * S ^ 3 ≤ G ^ 2 ∧ 4000 * S ^ 2 ≤ G ^ 2 ∧ 3 * G + 4 * 10 ^ 8 * S ^ 4 ≤ G ^ 2 := by
  have hS1 : 1 ≤ S := by linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  have h4 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by nlinarith
  have h3 : 0 ≤ S ^ 3 := by positivity
  have hSFifthLeNinth : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have h5 : 1000 * S ^ 3 ≤ S ^ 5 := by nlinarith
  have hS5Ge : (10 : ℝ) ^ 10 ≤ S ^ 5 := by
    have : S ^ 5 = S ^ 4 * S := by ring
    nlinarith
  have hS9Ge : 4 * 10 ^ 8 * S ^ 4 ≤ S ^ 9 := by
    have : S ^ 9 = S ^ 4 * S ^ 5 := by ring
    nlinarith
  have hS9Hundred : (100 : ℝ) ≤ S ^ 9 := by nlinarith
  have hOneLeG14 : 1 ≤ G := by linarith
  have hGLeGSq : G ≤ G ^ 2 := by nlinarith
  refine ⟨hOneLeG14, by linarith, by nlinarith, by nlinarith⟩

private theorem scaled_radius_height_bounds {S : ℝ} (hS : 100 ≤ S) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 10)) ∧ S * (20 * S * (1 + Real.log (S / S⁻¹ ^ 10))) ≤ 240 * S ^ 3 ∧
      0 ≤ 2000 * (S + 1) ∧ S * (2000 * (S + 1)) ≤ 4000 * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have he : S / S⁻¹ ^ 10 = S ^ 11 := by field_simp
  have hl : Real.log (S / S⁻¹ ^ 10) = 11 * Real.log S := by rw [he, Real.log_pow]; norm_num
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hLogSLeS : Real.log S ≤ S := by linarith [Real.log_le_sub_one_of_pos hS0]
  rw [hl]
  refine ⟨by positivity, ?_, by positivity, by nlinarith⟩
  have : 1 + 11 * Real.log S ≤ 12 * S := by linarith
  have hTwentyMulSSNonneg : 0 ≤ 20 * S * S := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hTwentyMulSSNonneg]

private theorem is_rat_smul_and_dist_reduce_le (w : Setup2) {a : w.A.M.F} {R denomBound S δ : ℝ} (ha : IsRat w.d a R denomBound) (hR : 0 ≤ R)
    (hDenomNonneg : 0 ≤ denomBound) {v : ∀ P : Nat.Primes, (w.A.res P).M.F} (hWitness : ∀ P, dist (w.A.restrictValue P a) (v P) ≤ δ)
    {c : ℝ≥0} (hc : (c : ℝ) ≤ S) :
    IsRat w.d (c • a) (S * R) (S * denomBound) ∧ ∀ P, dist (w.A.restrictValue P (c • a)) (c • v P) ≤ S * δ := by
  refine ⟨(ha.smul w.additionLawsExistIff c).mono (mul_le_mul_of_nonneg_right hc hR) (mul_le_mul_of_nonneg_right hc hDenomNonneg),
    fun P => ?_⟩
  rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul]
  exact mul_le_mul hc (hWitness P) dist_nonneg ((NNReal.coe_nonneg c).trans hc)

private theorem exists_is_rat_approx_add (w : Setup2) (ω : PrimeWeights2) {Q δ : ℝ} (hQ : 100 ≤ Q) (hδ : 1 / Q ≤ δ) (hδ₁ : δ ≤ 1)
    (hΛ : Q ^ 10 ≤ ω.Λ) {c b : w.A.M.F} {hDenomC radiusBound GaloisTransferData denomB : ℝ} (hNumLe2 : hDenomC ≤ Q) (hRb : radiusBound ≤ Q) (hBc : GaloisTransferData ≤ Q)
    (hDenomLe2 : denomB ≤ Q) (hc : IsRat w.d c hDenomC GaloisTransferData) (hb : IsRat w.d b radiusBound denomB)
    {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.ForMostGoodPrimes ε fun P => dist (w.A.restrictValue P c) (t P) ≤ e) (hbu : ∀ P, dist (w.A.restrictValue P b) (u P) ≤ e') :
    ∃ c', IsRat w.d c' (hDenomC + radiusBound + δ) (GaloisTransferData + denomB + 10 ^ 4 * (hDenomC + radiusBound + 1) * Real.log Q) ∧
      ω.ForMostGoodPrimes (ε + δ) fun P => dist (w.A.restrictValue P c') (t P ⊞₂ u P) ≤ e + e' + δ := by
  obtain ⟨c', hc', -, hm⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω hQ hδ hδ₁ hNumLe2 hRb hBc hDenomLe2 hΛ hc hb
  refine ⟨c', hc', PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hct hm) le_rfl fun P _ h => ?_⟩
  obtain ⟨h1, h2, -⟩ := h
  have h3 := dist_box_eq_of_compatible (w.A.restrictValue P c) (w.A.restrictValue P b) (t P) (u P)
  have h4 := dist_triangle (w.A.restrictValue P c') (w.A.restrictValue P c ⊞₂ w.A.restrictValue P b) (t P ⊞₂ u P)
  linarith [hbu P]

private theorem radius_height_step_bounds {S L δ B R H k : ℝ} (hS : 100 ≤ S) (hLPos11 : 0 ≤ L) (hL : L ≤ 2 * S) (hδ : δ ≤ 1)
    (hKLeThree2 : k ≤ 3) (hR : R ≤ (1 + 250 * k) * S ^ 3) (hH : H ≤ B + k * 10 ^ 8 * S ^ 4) :
    R + 240 * S ^ 3 + δ ≤ (1 + 250 * (k + 1)) * S ^ 3 ∧
      H + 4000 * S ^ 2 + 10 ^ 4 * (R + 240 * S ^ 3 + 1) * L ≤ B + (k + 1) * 10 ^ 8 * S ^ 4 := by
  have hSBound : 1 ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  have h4 : 4000 * S ^ 2 ≤ S ^ 4 := by
    have : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    nlinarith
  refine ⟨by nlinarith, ?_⟩
  have hk' := mul_le_mul_of_nonneg_right hKLeThree2 (by positivity : (0 : ℝ) ≤ S ^ 3)
  have hX : R + 240 * S ^ 3 + 1 ≤ 992 * S ^ 3 := by nlinarith
  have hSumMulLLe : (R + 240 * S ^ 3 + 1) * L ≤ 992 * S ^ 3 * (2 * S) :=
    (mul_le_mul_of_nonneg_right hX hLPos11).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have hFourthPower2 : S ^ 3 * S = S ^ 4 := by ring
  nlinarith

private theorem is_rat_add_approx_step (w : Setup2) (ω : PrimeWeights2) {S G B k : ℝ} (hS : 100 ≤ S) (hSPowLeG4 : S ^ 9 ≤ G)
    (hB : B ≤ 3 * G) (hLogBound28 : Real.log G ≤ S) (hΛ : G ^ 1000 ≤ ω.Λ) (hKLeThree2 : k ≤ 3) {c b : w.A.M.F}
    (hc : IsRat w.d c ((1 + 250 * k) * S ^ 3) (B + k * 10 ^ 8 * S ^ 4))
    (hb : IsRat w.d b (240 * S ^ 3) (4000 * S ^ 2)) {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.ForMostGoodPrimes ε fun P => dist (w.A.restrictValue P c) (t P) ≤ e) (hbu : ∀ P, dist (w.A.restrictValue P b) (u P) ≤ e') :
    ∃ c', IsRat w.d c' ((1 + 250 * (k + 1)) * S ^ 3) (B + (k + 1) * 10 ^ 8 * S ^ 4) ∧
      ω.ForMostGoodPrimes (ε + S⁻¹ ^ 10) fun P => dist (w.A.restrictValue P c') (t P ⊞₂ u P) ≤ e + e' + S⁻¹ ^ 10 := by
  obtain ⟨hOneLeG14, hGAux, hGAuxBound, hGSqBound⟩ := radius_height_le_growth_sq hS hSPowLeG4
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have hQ : 100 ≤ G ^ 2 := by nlinarith
  have hOneDivGSqLeInvSTenth : 1 / G ^ 2 ≤ S⁻¹ ^ 10 := by
    have hS10LeGSq : S ^ 10 ≤ G ^ 2 := by
      calc S ^ 10 = (S ^ 5) ^ 2 := by ring
        _ ≤ G ^ 2 := pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 9)).trans hSPowLeG4) 2
    rw [inv_pow, one_div]
    exact inv_anti₀ (by positivity) hS10LeGSq
  have hGSqPowTenLeLambda : (G ^ 2) ^ 10 ≤ ω.Λ := by
    calc (G ^ 2) ^ 10 = G ^ 20 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ hOneLeG14 (by norm_num)
      _ ≤ ω.Λ := hΛ
  have hLPos11 : 0 ≤ Real.log (G ^ 2) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have hSBound : (0 : ℝ) ≤ S ^ 3 := by positivity
  have hFourthPower2 : (0 : ℝ) ≤ S ^ 4 := by positivity
  have hNumLe2 : (1 + 250 * k) * S ^ 3 ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hKLeThree2 hSBound]
  have hBc : B + k * 10 ^ 8 * S ^ 4 ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hKLeThree2 hFourthPower2]
  obtain ⟨c', hc', hm⟩ :=
    exists_is_rat_approx_add w ω hQ hOneDivGSqLeInvSTenth hδ1 hGSqPowTenLeLambda hNumLe2 (by linarith) hBc hGAuxBound hc hb hct hbu
  obtain ⟨h1, h2⟩ := radius_height_step_bounds (B := B) hS hLPos11 hL hδ1 hKLeThree2 le_rfl le_rfl
  exact ⟨c', hc'.mono h1 h2, hm⟩

private theorem final_power_error_bounds {S : ℝ} (hS : 100 ≤ S) :
    1001 * S ^ 3 ≤ S ^ 7 ∧ 4 * 10 ^ 8 * S ^ 4 ≤ S ^ 30 ∧ 4 * S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * (S * S⁻¹ ^ 10 + S⁻¹ ^ 10) ≤ S⁻¹ ^ 8 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  have h4 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
    have : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    nlinarith
  have h5 : (10 : ℝ) ^ 10 ≤ S ^ 5 := by
    have : S ^ 5 = S ^ 4 * S := by ring
    nlinarith
  have hS5LeS26 : S ^ 5 ≤ S ^ 26 := pow_le_pow_right₀ hS1 (by norm_num)
  have hu0 : 0 < S⁻¹ := by positivity
  have hu : S⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hSMulInvEqOne : S * S⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hInvSEighthNonneg : 0 ≤ S⁻¹ ^ 8 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 3)]
  · have : S ^ 30 = S ^ 4 * S ^ 26 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 4)]
  · have : S⁻¹ ^ 10 = S⁻¹ ^ 9 * S⁻¹ := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S⁻¹ ^ 9)]
  · have e1 : S * S⁻¹ ^ 10 = S⁻¹ ^ 8 * S⁻¹ := by
      calc S * S⁻¹ ^ 10 = (S * S⁻¹) * (S⁻¹ ^ 8 * S⁻¹) := by ring
        _ = S⁻¹ ^ 8 * S⁻¹ := by rw [hSMulInvEqOne, one_mul]
    have e2 : S⁻¹ ^ 10 = S⁻¹ ^ 8 * (S⁻¹ * S⁻¹) := by ring
    rw [e1, e2]
    have : S⁻¹ * S⁻¹ ≤ S⁻¹ := by nlinarith
    nlinarith

theorem Setup2.exists_partition_index_sum_approx (w : Setup2) {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {y₀ : w.A.M.F}
    {B : ℝ} (hy₀ : IsRat w.d y₀ (S ^ 3) B) (hB : B ≤ 3 * G) {Γ Γ' : Type} {Z : SampleDomain → Γ} {X' : SampleDomain → Γ'}
    (hDataZ : Loc Z) (hX' : Loc X') (hHZLe2 : H Z ≤ S ^ 2) (hHXLe2 : H X' ≤ S ^ 2) {I I' : Finset CoordSlot}
    (hI : H (restrictTo I) ≤ S ^ 2) (hI' : H (restrictTo I') ≤ S ^ 2) {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hT : (T : ℝ) ≤ S) :
    ∃ y, IsRat w.d y (S ^ 7) (B + S ^ 30) ∧ ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P =>
      dist (w.A.restrictValue P y) ((((w.A.restrictValue P y₀ ⊞₂ θ • partitionValue (w.A.res P) X') ⊞₂ T • partitionValue (w.A.res P) Z) ⊞₂
        T • indexElement (w.A.res P) I) ⊞₂ θ • indexElement (w.A.res P) I') ≤ S⁻¹ ^ 8 := by
  obtain ⟨hS, hRegFirst, hRegSecond, hΛ⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hSPowLeG4 : S ^ 9 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans hRegFirst
  obtain ⟨hr0, hr, hRThird, hh⟩ := scaled_radius_height_bounds hS
  have hInvSTenthPos : 0 < S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have hn : ∀ J : Finset CoordSlot, H (restrictTo J) ≤ S ^ 2 → norm2 (indexElement w.A.toEquivariantModel J) ≤ S := fun J hHLe => by
    have h := (indexElement_moments_and_norm_sq (W := w.A.toEquivariantModel) J).2
    nlinarith [normOf_nonneg (indexElement w.A.toEquivariantModel J)]
  obtain ⟨a1, ha1Spec, -, hv1⟩ := exists_rat_near_partition w.additionLawsExistIff hX' hS1 hInvSTenthPos hδ1 hHXLe2
  obtain ⟨a2, ha2Spec, -, hv2⟩ := exists_rat_near_partition w.additionLawsExistIff hDataZ hS1 hInvSTenthPos hδ1 hHZLe2
  obtain ⟨a3, ha3Spec, -, hv3⟩ := exists_rat_near_index w.additionLawsExistIff I hS1 hInvSTenthPos hδ1 (hn I hI)
  obtain ⟨coeffFour, ha4, -, hv4⟩ := exists_rat_near_index w.additionLawsExistIff I' hS1 hInvSTenthPos hδ1 (hn I' hI')
  obtain ⟨hb1, hFirstProduct⟩ := is_rat_smul_and_dist_reduce_le w ha1Spec hr0 hRThird hv1 hθ
  obtain ⟨hb2, hSecondProduct⟩ := is_rat_smul_and_dist_reduce_le w ha2Spec hr0 hRThird hv2 hT
  obtain ⟨hBIBound, hIProduct⟩ := is_rat_smul_and_dist_reduce_le w ha3Spec hr0 hRThird hv3 hT
  obtain ⟨hBIPrimeBound, hIPrimeProduct⟩ := is_rat_smul_and_dist_reduce_le w ha4 hr0 hRThird hv4 hθ
  have hy : IsRat w.d y₀ ((1 + 250 * 0) * S ^ 3) (B + 0 * 10 ^ 8 * S ^ 4) := hy₀.mono (by norm_num) (by norm_num)
  have m0 : ω.ForMostGoodPrimes 0 fun P => dist (w.A.restrictValue P y₀) (w.A.restrictValue P y₀) ≤ 0 :=
    PrimeWeights2.forMostGoodPrimes_zero_of_forall ω fun P _ => by simp
  obtain ⟨c1, hc1, m1⟩ := is_rat_add_approx_step w ω hS hSPowLeG4 hB hRegSecond hΛ (by norm_num) hy (hb1.mono hr hh) m0 hFirstProduct
  obtain ⟨c2, hcBound, hRhoInvMul⟩ :=
    is_rat_add_approx_step w ω hS hSPowLeG4 hB hRegSecond hΛ (by norm_num) hc1 (hb2.mono hr hh) m1 hSecondProduct
  obtain ⟨coeffThree, hc3, hBound2⟩ :=
    is_rat_add_approx_step w ω hS hSPowLeG4 hB hRegSecond hΛ (by norm_num) hcBound (hBIBound.mono hr hh) hRhoInvMul hIProduct
  obtain ⟨slotLabels, hcFour, hSlotBound⟩ :=
    is_rat_add_approx_step w ω hS hSPowLeG4 hB hRegSecond hΛ (by norm_num) hc3 (hBIPrimeBound.mono hr hh) hBound2 hIPrimeProduct
  obtain ⟨f1, f2, hf12Spec, hf12Aux⟩ := final_power_error_bounds hS
  refine ⟨slotLabels, hcFour.mono (by norm_num; linarith) (by norm_num; linarith), ?_⟩
  exact PrimeWeights2.ForMostGoodPrimes.mono ω hSlotBound (by linarith) fun P _ h => h.trans (by linarith)

end ZeroEstimates
