/- Reading edition
Proves that ideal vanishing survives clearing and inverting denominators, then combines
scaling and quotient estimates to establish the quotient height step.
-/

import P.NumberFields.A.AuxiliaryRelationReductionInterfaces
import P.Vojta.Q.QuotientHeightEstimates

noncomputable section
namespace ArithmeticCore.NumberFields.PeriodBounds.ExplicitInequalities2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination ArithmeticCore.V.QuotientClosure
open StatementData (ht)
open ArithmeticCore.V.Vojta (Bounded2 QuotientHeightBound)
open Fintype (card)

namespace DegreeOneTransferOfAuxiliaryBounds

theorem vanishes_on_ideal_of_reduction {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : VanishesOnIdeal I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : VanishesOnIdeal I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := HeightEstimates2.eval_homogeneous_scale (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have hXZero : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := HeightEstimates2.eval_homogeneous_scale (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have hSqrtBound3 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i, (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [hSqrtBound3, hXZero, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem log_norm_le_log_house {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : logNorm2 x ≤ logHouse x := by
  have h := ((ArithmeticCore.V.QuotientClosure.period_height_bounds F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm2
  rw [div_le_iff₀ hd]
  linarith

end DegreeOneTransferOfAuxiliaryBounds

open DegreeOneTransferOfAuxiliaryBounds ArithmeticCore.V.Vojta.TransferCertificate.DegreeOneTransferOfAuxiliaryBounds ArithmeticCore.V.QuotientClosure.HeightEstimates2 in
theorem degree_one_transfer_of_auxiliary_bounds : DegreeOneTransferOfAuxiliaryBounds := by
  intro scale denominator G G' hGG' decomposition2 merge jacobianMatrix input quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C0 r hW hn
    hK5 hForms hsize hcover hδ hCNonneg hr
  classical
  have hG := hGG'.1
  have house := ArithmeticCore.V.QuotientClosure.period_height_bounds
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have hgAux : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hDeltaNonneg : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, hDen, hCofValue, hNumBounded, hpres⟩ := jacobianMatrix γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (periodRepresentationBound_mono3 hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (periodRepresentationBound_mono3 hcover (by omega)) (bounded_mono100 hDen (by omega)) (bounded_mono100 hCofValue (by omega))
    (fun l => bounded_mono100 (hNumBounded l) (by omega))
  obtain ⟨ConsistentWithZero, hzAux4⟩ : ∃ ConsistentWithZero : ℕ, ConsistentWithZero = univariateHeightBound G g := ⟨_, rfl⟩
  obtain ⟨IsPlaneNorm, hMerge, hWeightBound⟩ := merge ζ φ (n * k) (ConsistentWithZero + g * g + g) (ConsistentWithZero : ℝ) (by omega)
    (by exact_mod_cast (show ConsistentWithZero ≤ ConsistentWithZero + g * g + g by omega))
  obtain ⟨km, hkm2⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + IsPlaneNorm + (g + 1) ^ 4 := ⟨_, rfl⟩
  have hCardLe22 : card (σ ⊕ ν) ≤ g := by omega
  have hFourBound : g * g + 2 * g + 2 ≤ (g + 1) ^ 4 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), hg1]
  have hSizeBound28 : card (σ ⊕ ν) * g ≤ g * g := Nat.mul_le_mul hCardLe22 le_rfl
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have hKAddOneLeKm : k + 1 ≤ km := by omega
  have hKmPos : 0 < km := by omega
  have hMergeBoundLeKm : (IsPlaneNorm : ℝ) ≤ km := by exact_mod_cast (show IsPlaneNorm ≤ km by omega)
  have hKSigmaNonneg : (card (σ ⊕ ν) : ℝ) * g + 2 ≤ km := by
    exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ km by omega)
  have hDCard : (card γ : ℝ) + 2 ≤ km := by exact_mod_cast (show card γ + 2 ≤ km by omega)
  have hMulAux7 : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have hKmCastPos : (0 : ℝ) < km := by exact_mod_cast hKmPos
  have hInvLeHalf : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hKmCastPos two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right hMulAux7 hDeltaNonneg.le, hδ]
  obtain ⟨depthScaleCeiling, hMemSpan⟩ : ∃ depthScaleCeiling : ℕ, depthScaleCeiling = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have hCoordAux5 : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hgQuadratic : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨scaleUpper, hRhoAux4, hRhoSpec2⟩ := decomposition2 (Option γ) (GridBoundary (σ ⊕ ν) φ) (HasTranscendenceBound ζ φ) (Option σ) den num
    GridBoundary.coordinate8 (.inr (.inr 0)) n km e depthScaleCeiling r hn hKmPos
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (bounded_mono100 hDen (by omega)) (fun l => bounded_mono100 (hNumBounded l) (by omega))
    (by
      have : (g : ℝ) ≤ depthScaleCeiling := by exact_mod_cast (show g ≤ depthScaleCeiling by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have hScalePos11 : 0 < scaleUpper := by
    by_contra h
    have : (G depthScaleCeiling : ℝ) * scaleUpper ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [hRhoAux4, this]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (card γ + 3) * G depthScaleCeiling + (4 * IsPlaneNorm + 1) * g + 1 := ⟨_, rfl⟩
  have hchain : G depthScaleCeiling ≤ G' g ∧ T ≤ G' g := by
    have relativeMass : g ≤ G^[0] g := le_rfl
    have hOrbit : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.add_two_le_growth g; show g + 1 ≤ G g; omega
    have hOneLeG3 : 1 ≤ G^[1] g := by have := hG.add_two_le_growth g; show 1 ≤ G g; omega
    have hTwoLeG : 2 ≤ G^[1] g := by have := hG.add_two_le_growth g; show 2 ≤ G g; omega
    have hFourLeG : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have hEightLeIterate : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_iterate g)
    have hCardLeG : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have sq := hG.twice_pow_le l1 hTwoLeG
    have fourCoordinateTensor := hG.twice_pow_le l1 hFourLeG
    have a1 := (add_and_mul_le_iterate_max_succ hG hOrbit sq).2
    have a2 := (add_and_mul_le_iterate_max_succ hG relativeMass l1).2
    have a3 := (add_and_mul_le_iterate_max_succ hG hOneLeG3 a1).1
    have hMulLeftLe := (add_and_mul_le_iterate_max_succ hG a3 a2).1
    have hMulRightLe := (add_and_mul_le_iterate_max_succ hG l1 hMulLeftLe).2
    have hGrowth10 := (le_of_eq hzAux4).trans (add_and_mul_le_iterate_max_succ hG hMulRightLe a1).1
    have b1 := (add_and_mul_le_iterate_max_succ hG relativeMass relativeMass).2
    have first_index_card_le_two_pow_T := (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG hGrowth10 b1).1 relativeMass).1
    have nm := hMerge.trans (hG.growth_le_step first_index_card_le_two_pow_T)
    have c2 := hG.growth_le_step (add_and_mul_le_iterate_max_succ hG relativeMass b1).1
    have slotLabels := hG.growth_le_step (add_and_mul_le_iterate_max_succ hG c2 relativeMass).1
    have hGrowthStep2 := (le_of_eq hkm2).trans (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG slotLabels nm).1 fourCoordinateTensor).1
    have hGrowthCombined := (le_of_eq hMemSpan).trans (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG hGrowthStep2 c2).1 (add_and_mul_le_iterate_max_succ hG hEightLeIterate sq).2).1
    have f1 := hG.growth_le_step hGrowthCombined
    have hEstimate13 : card γ + 3 ≤ G^[max 0 1 + 1] g := le_trans (by omega) (add_and_mul_le_iterate_max_succ hG hCardLeG hFourLeG).1
    have zilber_pink_of_orthogonal_to_both := (add_and_mul_le_iterate_max_succ hG hEstimate13 f1).2
    have hPowSevenLe := (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG hFourLeG nm).2 hOneLeG3).1
    have t10 := (add_and_mul_le_iterate_max_succ hG (add_and_mul_le_iterate_max_succ hG zilber_pink_of_orthogonal_to_both (add_and_mul_le_iterate_max_succ hG hPowSevenLe relativeMass).2).1 hOneLeG3).1
    exact ⟨hGG'.le f1 (by decide), hGG'.le ((le_of_eq hT).trans t10) (by decide)⟩
  obtain ⟨hRhoPositive, hRhoPos⟩ : ∃ hRhoPositive : ℝ, hRhoPositive = min 1 (min (scaleUpper / (card γ + 3)) (δ / (4 * IsPlaneNorm + 1))) := ⟨_, rfl⟩
  have hScalePos : 0 < hRhoPositive := by rw [hRhoPos]; positivity
  have hRhoOne2 : hRhoPositive ≤ 1 := by rw [hRhoPos]; exact min_le_left _ _
  have hLeDiv : hRhoPositive ≤ scaleUpper / (card γ + 3) := by
    rw [hRhoPos]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hEpsBound8 : hRhoPositive ≤ δ / (4 * IsPlaneNorm + 1) := by
    rw [hRhoPos]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hAPos : (0 : ℝ) < card γ + 3 := by positivity
  have hBPos : (0 : ℝ) < 4 * IsPlaneNorm + 1 := by positivity
  have hMulLe13 : ((card γ : ℝ) + 2) * hRhoPositive ≤ scaleUpper := by
    have := (le_div_iff₀ hAPos).mp hLeDiv
    linarith
  have hSmallDelta : 4 * (IsPlaneNorm : ℝ) * hRhoPositive ≤ δ := by
    have := (le_div_iff₀ hBPos).mp hEpsBound8
    linarith
  have hScaleLe16 : hRhoPositive ≤ scaleUpper := by
    have : (0 : ℝ) ≤ card γ + 1 := by positivity
    nlinarith only [hMulLe13, this, hScalePos]
  have hOneLeMul2 : 1 ≤ (G' g : ℝ) * hRhoPositive := by
    have hTR : (T : ℝ) = (card γ + 3) * G depthScaleCeiling + (4 * IsPlaneNorm + 1) * g + 1 := by rw [hT]; push_cast; ring
    have hT1 : 1 ≤ (T : ℝ) * hRhoPositive := by
      rw [hRhoPos, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (card γ + 3) * G depthScaleCeiling + (4 * IsPlaneNorm + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ hAPos, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hRhoAux4 hAPos.le
        have h2 : (0 : ℝ) ≤ ((4 * IsPlaneNorm + 1) * g + 1) * scaleUpper := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ hBPos, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ hBPos.le
        have h2 : (0 : ℝ) ≤ ((card γ + 3) * G depthScaleCeiling + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact hT1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hchain.2) hScalePos.le)
  have hOneLe30 : 1 ≤ G' g := by
    rcases Nat.eq_zero_or_pos (G' g) with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hOneLeMul2; linarith
    · exact h
  refine ⟨hRhoPositive, hOneLeMul2, ?_⟩
  intro F _ _ J c t ϑ a b hTotalBound2 hI hc hTMul hComparisonStep hD hRoot5 hβ hfin hinf horder
  have hs1 : 1 ≤ logDegreeDiscScale (G' g) F := ((scale F).2 (G' g)).1
  have hfE : fieldConstant2 F ≤ logDegreeDiscScale (G' g) F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hOneLe30
  have hJNonneg : 0 < J := by
    by_contra h
    have : hRhoPositive * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hScalePos.le (not_lt.mp h)
    linarith only [this, hTotalBound2, hs1]
  have hRhoLe4 : hRhoPositive * J ≤ J := mul_le_of_le_one_left hJNonneg.le hRhoOne2
  have hJ1 : 1 ≤ J := by linarith only [hRhoLe4, hTotalBound2, hs1]
  have hFBound4 : fieldConstant2 F ≤ hRhoPositive * J := hfE.trans hTotalBound2
  have hCostLeJ : fieldConstant2 F ≤ J := hFBound4.trans hRhoLe4
  have hdNonneg : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have hgStep : (0 : ℝ) ≤ g * J := by positivity
  have hMulBound : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right hCNonneg hJNonneg.le
  have hJBound : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [hJNonneg]
  have hcLarge : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by linarith only [hc i, hRhoLe4, hgStep]
  have htBound4 : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (hTMul l).trans (hMulBound.trans hJBound)
  have hThetaMem18 : ht ϑ ≤ (g + 1) * J := hComparisonStep.trans (hMulBound.trans hJBound)
  have hz : ∀ f i, ht (evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D) ≤ (ConsistentWithZero : ℝ) * J := fun f i => by
    rw [hzAux4]; exact ht_eval_quotient_le quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ hcLarge htBound4 hThetaMem18
  have hBetaAux6 : ∀ f, evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D ≠ 0 ∧
      ht (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) ≤ (ConsistentWithZero : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [hzAux4]; exact ht_eval_quotient_le quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ hcLarge htBound4 hThetaMem18⟩
  obtain ⟨hMem8, hInvLogMulLe, hDenomSpec, hDenomLe, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, hInvLogMulLe2, hMtAux, hDenominatorBound, hDenom2⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (hRhoPositive * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, hRhoPositive * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J :=
          Finset.sum_le_sum fun l _ => (hTMul l).trans hMulBound
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hB3 : ∑ g ∈ Finset.univ, ht (c g) + 2 * fieldConstant2 F ≤ scaleUpper * J := by
    have := mul_le_mul_of_nonneg_right hMulLe13 hJNonneg.le
    nlinarith only [hSc, hFBound4, this]
  have hBounded2_2 : ∑ g ∈ Finset.univ, ht (c g) + 2 * fieldConstant2 F ≤ km * J := by
    have h1 := mul_le_mul_of_nonneg_right hDCard hJNonneg.le
    have h2 : (card γ : ℝ) * (hRhoPositive * J) ≤ card γ * J := mul_le_mul_of_nonneg_left hRhoLe4 (Nat.cast_nonneg _)
    nlinarith only [hSc, hCostLeJ, h1, h2]
  have hSumLe2 : ∑ l ∈ Finset.univ, ht (t l) + 2 * fieldConstant2 F ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hKSigmaNonneg hJNonneg.le
    nlinarith only [hSt, hCostLeJ, this]
  obtain ⟨nn, ww, coordFunction, gg, U, M, μ, upperBound2, heightBound, hNormEq, hyg, hNuLe3, hNuPrime, hU3, hMuLeHi, hMBound, hRewrite4, hMuDivPos, hS0, auxiliaryBlockCompatibility, hnorm⟩ :=
    hWeightBound F J (fun f i => evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D)
      (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b hCostLeJ hz hBetaAux6 hfin hinf
  obtain ⟨nonzeroIndex, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have hBaseAux : ∀ x : 𝓞 F, 0 ≤ logHouse x := fun x => ((house F).2 x 0).2.2.2.1
  have hUpperBoundNonneg : 0 ≤ upperBound2 := (hBaseAux _).trans (hNormEq nonzeroIndex true).2.1
  let x : GridBoundary (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt hInvLogMulLe2)
    (Sum.elim (fun q => if q.2 = 2 then coordFunction q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : HasTranscendenceBound ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let traceOrthogonalCenter : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim hMem8 hInvLogMulLe
  let τ : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then heightBound / J else if q.2 = 3 then (km : ℝ) else upperBound2 / J)
        (fun j => if j = 0 then (km : ℝ) else logHouse M / J)))
    (fun o => o.elim (km : ℝ) fun _ => upperBound2 / J)
  have hxd : ∀ f s, x (GridBoundary.exists_shift_large_norm_denominator f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = coordFunction f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hDenom2 l (Finset.mem_univ _)).1) hRoot5
  dsimp only at hP
  obtain ⟨hPLeft, -, hPRight⟩ := hP
  have hScale := fun j s => sections_of_period_bounds (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (evaluationHom2 c t 𝒜.D)
    (fun f => evalCoeffPoly c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (GridBoundary.exists_shift_large_norm_denominator f true)) ^ (n * k)
      / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) =
      ∑ f, (coordFunction f : F) * nn f true ^ (n * k) / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have hSBound : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (GridBoundary.exists_shift_large_norm_denominator f false)) ^ (n * k)
      / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hProdBound : ∏ f, evalCoeffPoly c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hNonzero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (evaluationHom2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine hPLeft.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hNonzero hDenomSpec)
    · exact isUnit_iff_ne_zero.mpr (hNonzero hMtAux)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hNonzero (hNormEq f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hNonzero hU3)
      · exact isUnit_iff_ne_zero.mpr (hNonzero hMBound)
    · rw [hScale, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hProdBound hS0)
  have hden : algebraMap (𝓞 F) F (evaluationHom2 c' x den) =
      evaluationHom2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := coe_eval_params_and_vars _ _ _
  have hrel := (hPRight hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show evaluationHom2 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D) := ((hNormEq f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hScale, hScale, hS, hSBound]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalCoeffPoly c t ϑ (𝒜.β f)) * auxiliaryBlockCompatibility⟩
  have hMergeBoundJLeKmJ : (IsPlaneNorm : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hMergeBoundLeKm hJNonneg.le
  have hPoint4 : IntegralPresentationData den num km (G depthScaleCeiling) scaleUpper J c' traceOrthogonalCenter τ hMem8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmono := ((scale F).2 (G depthScaleCeiling)).2.2 (G' g) hchain.1
      have := mul_le_mul_of_nonneg_right hScaleLe16 hJNonneg.le
      linarith only [hmono, hTotalBound2, this]
    · intro o
      cases o with
      | none => exact hDenomLe.trans hB3
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans hB3
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨hDenominatorBound.trans hSumLe2, le_rfl⟩
        | some l => exact ⟨(hDenom2 l (Finset.mem_univ _)).2.trans hSumLe2, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show logHouse (nn f false) ≤ upperBound2 / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']; exact (hNormEq f false).2.1
          · show upperBound2 / J ≤ km
            rw [div_le_iff₀ hJNonneg]; exact hNuLe3.trans hMergeBoundJLeKmJ
        · refine ⟨?_, ?_⟩
          · show logHouse (nn f true) ≤ upperBound2 / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']; exact (hNormEq f true).2.1
          · show upperBound2 / J ≤ km
            rw [div_le_iff₀ hJNonneg]; exact hNuLe3.trans hMergeBoundJLeKmJ
        · refine ⟨?_, ?_⟩
          · show logHouse (coordFunction f) ≤ heightBound / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']; exact (hyg f).1
          · show heightBound / J ≤ km
            rw [div_le_iff₀ hJNonneg]; exact hNuPrime.trans hMergeBoundJLeKmJ
        · refine ⟨?_, le_rfl⟩
          show logHouse (gg f) ≤ km * J
          exact (hyg f).2.trans hMergeBoundJLeKmJ
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show logHouse U ≤ km * J
          exact hMuLeHi.trans hMergeBoundJLeKmJ
        · refine ⟨?_, ?_⟩
          · show logHouse M ≤ logHouse M / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']
          · show logHouse M / J ≤ km
            rw [div_le_iff₀ hJNonneg]
            exact (hRewrite4.trans (mul_le_mul_of_nonneg_left hCostLeJ (Nat.cast_nonneg IsPlaneNorm))).trans hMergeBoundJLeKmJ
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show logHouse μ ≤ km * J
          exact hMuDivPos.trans hMergeBoundJLeKmJ
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show logHouse (ww f s i) ≤ upperBound2 / J * J
            rw [div_mul_cancel₀ _ hJNonneg.ne']; exact ((hNormEq f s).2.2 i).2
          · show upperBound2 / J ≤ km
            rw [div_le_iff₀ hJNonneg]; exact hNuLe3.trans hMergeBoundJLeKmJ
    · intro h0
      have hAtZero : evaluationHom2 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, hAtZero, map_zero])
    · intro l
      show evaluationHom2 c' x den * w' l = evaluationHom2 c' x (num l)
      apply inj
      rw [map_mul, hden, coe_eval_params_and_vars]
      exact hrel l
    · exact ⟨hDenomSpec, (log_norm_le_log_house hMem8).trans (hDenomLe.trans hBounded2_2)⟩
  have hHeightSumNonneg : 0 ≤ logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound2 / J) := by
    have := hBaseAux M
    have := (hBaseAux _).trans (hyg nonzeroIndex).1
    positivity
  have hLogNorm : (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound2 / J) + 1 / km) * J ≤
      logNorm2 (traceOrthogonalCenter (.inl (.inr (.inr 0)))) := by
    show _ ≤ logNorm2 U
    have expand : (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound2 / J) + 1 / km) * J =
        logHouse M + (heightBound + ((n * k : ℕ) : ℝ) * upperBound2) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have reduction_main2 : δ * J ≤ negativeLocalLogSum (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ hdNonneg]; linarith only [horder]
    have h_a : (IsPlaneNorm : ℝ) * fieldConstant2 F ≤ IsPlaneNorm * (hRhoPositive * J) := mul_le_mul_of_nonneg_left hFBound4 (Nat.cast_nonneg IsPlaneNorm)
    have h_c : 4 * (IsPlaneNorm : ℝ) * hRhoPositive * J ≤ δ * J := mul_le_mul_of_nonneg_right hSmallDelta hJNonneg.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hInvLeHalf hJNonneg.le
    nlinarith only [hnorm, reduction_main2, hRewrite4, h_a, h_c, h_e]
  have hFrameCond : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), km < p → IsUnit (s hMem8) →
      WeightedCopyFamily p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) GridBoundary.coordinate8 (.inr (.inr 0)) τ
        (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound2 / J)) e km := by
    intro p _ s hp hsN
    have hu : s hMem8 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hPreserved := vanishes_on_ideal_of_reduction hI hMem8 hInvLogMulLe (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    obtain ⟨m, Q, A, R, h, hhNonneg2, hDegreeBound4, hFormBound2, hQ⟩ := hForms p (by omega) _ hPreserved
    have hNormalizedCoords : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (hInvLogMulLe g)) := fun g => by
      show s (hInvLogMulLe g) = s hMem8 * (↑hsN.unit⁻¹ * s (hInvLogMulLe g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (GridBoundary.exists_shift_large_norm_denominator f true)) ≤ upperBound2 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ heightBound / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ upperBound2 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ hNormalizedCoords m Q A R h hhNonneg2 hDegreeBound4 hFormBound2 hQ τ (upperBound2 / J) (heightBound / J) (div_nonneg hUpperBoundNonneg hJNonneg.le) hτ km hkk'
  have hEvalEq6 := hRhoSpec2 F J _ c' traceOrthogonalCenter τ hMem8 hPoint4 hHeightSumNonneg hLogNorm hFrameCond
  exact bounded_relation_of_homogeneous house _ mt hMtAux (fun l => hInvLogMulLe2 (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => (hDenom2 (.inl l) (Finset.mem_univ _)).1) hEvalEq6

end ArithmeticCore.NumberFields.PeriodBounds.ExplicitInequalities2
