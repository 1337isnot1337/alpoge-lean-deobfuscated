/- Reading edition
Shows derivations kill the constants two and three, and differentiates the curve relation
for the shifted abscissa to derive second order and parameter variation identities.
-/

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.V.RatFuncDerivations

variable {SampleDomain : Type} [Field SampleDomain] (d e : Derivation ℤ (RatFunc SampleDomain) (RatFunc SampleDomain))

theorem derivation_two_eq_zero (D : Derivation ℤ (RatFunc SampleDomain) (RatFunc SampleDomain)) : D (2 : RatFunc SampleDomain) = 0 := by
  have h := D.map_natCast 2
  rwa [Nat.cast_ofNat] at h

theorem derivation_three_eq_zero (D : Derivation ℤ (RatFunc SampleDomain) (RatFunc SampleDomain)) : D (3 : RatFunc SampleDomain) = 0 := by
  have h := D.map_natCast 3
  rwa [Nat.cast_ofNat] at h

theorem map_torsion_eq_reduced_mul_vec (paired_bounds_of_height_and_growth limitForm beta2 X F pairedRowProduct : RatFunc SampleDomain) (hDetNe6 : d F = pairedRowProduct) (hqAux : d paired_bounds_of_height_and_growth = 0) (hdr : d limitForm = 0)
    (hdn : d beta2 = 0) (hV2 : F * d X ^ 2 = beta2 * (X ^ 3 - 3 * paired_bounds_of_height_and_growth * X + 2 * limitForm)) (hX1 : d X ≠ 0) :
    pairedRowProduct * d X + 2 * F * d (d X) = 3 * beta2 * (X ^ 2 - paired_bounds_of_height_and_growth) := by
  have h := congrArg d hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero, smul_eq_mul,
    nsmul_eq_mul, hDetNe6, hqAux, hdr, hdn] at h
  apply mul_left_cancel₀ hX1
  linear_combination h

theorem pathRayCut (x ad_intertwine twistedBlock paired_bounds_of_height_and_growth limitForm beta2 boundedNormalizedHeight k1_2 k2 logBalancedWordCount X F pairedRowProduct : RatFunc SampleDomain)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d ad_intertwine = 0) (heAux : e ad_intertwine = 1)
    (hqAux : d paired_bounds_of_height_and_growth = 0) (heq : e paired_bounds_of_height_and_growth = 2 * paired_bounds_of_height_and_growth * k1_2 - 2 * limitForm * k2)
    (hdr : d limitForm = 0) (preliminary_input_proof : e limitForm = 3 * limitForm * k1_2 - 3 * paired_bounds_of_height_and_growth ^ 2 * k2)
    (hdn : d beta2 = 0) (hElim2 : e beta2 = 0) (hda : d boundedNormalizedHeight = 0) (hdExponentZero : d k1_2 = 0) (hdShiftZero : d k2 = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - ad_intertwine)) (hOneLeF : pairedRowProduct = 3 * x ^ 2 - 2 * (1 + ad_intertwine) * x + ad_intertwine)
    (hV1 : X = x + twistedBlock - (pairedRowProduct * logBalancedWordCount + 2 * F * d logBalancedWordCount))
    (hV2 : F * d X ^ 2 = beta2 * (X ^ 3 - 3 * paired_bounds_of_height_and_growth * X + 2 * limitForm))
    (hX1 : d X ≠ 0) (hF0 : F ≠ 0) (ha : 2 * boundedNormalizedHeight * ad_intertwine * (ad_intertwine - 1) = 1) :
    pairedRowProduct * ((e X - (k2 * X ^ 2 + k1_2 * X - 2 * paired_bounds_of_height_and_growth * k2) + 2 * boundedNormalizedHeight * x * (x - 1) * d X -
               k2 * F * logBalancedWordCount * d X) / (d X * F)) +
      2 * F * d ((e X - (k2 * X ^ 2 + k1_2 * X - 2 * paired_bounds_of_height_and_growth * k2) + 2 * boundedNormalizedHeight * x * (x - 1) * d X -
          k2 * F * logBalancedWordCount * d X) / (d X * F)) =
      (k1_2 - k2 * twistedBlock - 2 * boundedNormalizedHeight * ad_intertwine) + (2 * boundedNormalizedHeight - k2) * x := by
  have hDetNe6 : d F = pairedRowProduct := by
    rw [hF, hOneLeF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, heAux]
    ring
  have hMatchesTorsion := map_torsion_eq_reduced_mul_vec d paired_bounds_of_height_and_growth limitForm beta2 X F pairedRowProduct hDetNe6 hqAux hdr hdn hV2 hX1
  have hESq := congrArg e hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero, smul_eq_mul,
    nsmul_eq_mul, heF, heq, preliminary_input_proof, hElim2, ← hcomm X] at hESq
  obtain ⟨z, hzDef⟩ : ∃ z, z = (e X - (k2 * X ^ 2 + k1_2 * X - 2 * paired_bounds_of_height_and_growth * k2) + 2 * boundedNormalizedHeight * x * (x - 1) * d X -
      k2 * F * logBalancedWordCount * d X) / (d X * F) := ⟨_, rfl⟩
  rw [← hzDef]
  have hz : z * (d X * F) = e X - (k2 * X ^ 2 + k1_2 * X - 2 * paired_bounds_of_height_and_growth * k2) + 2 * boundedNormalizedHeight * x * (x - 1) * d X -
      k2 * F * logBalancedWordCount * d X := by
    rw [hzDef]; exact div_mul_cancel₀ _ (mul_ne_zero hX1 hF0)
  have hzDist := congrArg d hz
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero, smul_eq_mul,
    nsmul_eq_mul, Derivation.map_one_eq_zero, hDetNe6, hdx, hqAux, hda, hdExponentZero, hdShiftZero] at hzDist
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hX1) hF0)
  linear_combination (norm := skip) (2 * F * d X) * hzDist +
    (-z * F * d X + 2 * boundedNormalizedHeight * x * (x - 1) * d X - k2 * F * logBalancedWordCount * d X) * hMatchesTorsion -
    3 * beta2 * (X ^ 2 - paired_bounds_of_height_and_growth) * hz + hESq - (3 * k2 * X + 3 * k1_2) * hV2 - k2 * F * d X ^ 2 * hV1 -
    x * (x - 1) * d X ^ 2 * ha
  subst hF hOneLeF
  ring1

theorem hEstimate21 (x ad_intertwine twistedBlock paired_bounds_of_height_and_growth beta2 boundedNormalizedHeight logBalancedWordCount X F pairedRowProduct : RatFunc SampleDomain)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d ad_intertwine = 0) (heAux : e ad_intertwine = 1)
    (hdn : d beta2 = 0) (hDeg5 : d twistedBlock = 0) (hda : d boundedNormalizedHeight = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - ad_intertwine)) (hOneLeF : pairedRowProduct = 3 * x ^ 2 - 2 * (1 + ad_intertwine) * x + ad_intertwine)
    (hV1 : X = x + twistedBlock - (pairedRowProduct * logBalancedWordCount + 2 * F * d logBalancedWordCount))
    (hMatchesTorsion : pairedRowProduct * d X + 2 * F * d (d X) = 3 * beta2 * (X ^ 2 - paired_bounds_of_height_and_growth))
    (hη : e X = (2 * boundedNormalizedHeight * X ^ 2 + 2 * boundedNormalizedHeight * (twistedBlock + ad_intertwine) * X - 2 * paired_bounds_of_height_and_growth * (2 * boundedNormalizedHeight)) -
      2 * boundedNormalizedHeight * x * (x - 1) * d X + 2 * boundedNormalizedHeight * F * logBalancedWordCount * d X)
    (hn : beta2 ≠ 0) (ha : 2 * boundedNormalizedHeight * ad_intertwine * (ad_intertwine - 1) = 1) :
    pairedRowProduct * (e logBalancedWordCount + boundedNormalizedHeight * (d X / beta2 + (X + 3 * x - 2 - twistedBlock) * logBalancedWordCount + 2 * x * (x - 1) * d logBalancedWordCount - 1)) +
      2 * F * d (e logBalancedWordCount + boundedNormalizedHeight * (d X / beta2 + (X + 3 * x - 2 - twistedBlock) * logBalancedWordCount + 2 * x * (x - 1) * d logBalancedWordCount - 1)) =
      (e twistedBlock - boundedNormalizedHeight * (twistedBlock ^ 2 + 2 * ad_intertwine * twistedBlock + ad_intertwine - paired_bounds_of_height_and_growth)) + 0 * x := by
  have hDetNe6 : d F = pairedRowProduct := by
    rw [hF, hOneLeF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, heAux]
    ring
  have hdProduct : d pairedRowProduct = 6 * x - 2 * (1 + ad_intertwine) := by
    rw [hOneLeF]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hdx, hdl]
    ring
  have heProduct : e pairedRowProduct = -(2 * x - 1) := by
    rw [hOneLeF]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hex, heAux]
    ring
  have heRelation := congrArg e hV1
  simp only [Derivation.leibniz, map_add, map_sub, derivation_two_eq_zero, smul_eq_mul, hex, heF, heProduct,
    ← hcomm logBalancedWordCount] at heRelation
  have hdRelation := congrArg d hV1
  simp only [Derivation.leibniz, map_add, map_sub, derivation_two_eq_zero, smul_eq_mul, hdx, hDeg5, hDetNe6, hdProduct] at hdRelation
  have hinv : beta2 * beta2⁻¹ = 1 := mul_inv_cancel₀ hn
  have hSecondDerivEq : pairedRowProduct * (d X * beta2⁻¹) + 2 * F * (d (d X) * beta2⁻¹) = 3 * (X ^ 2 - paired_bounds_of_height_and_growth) := by
    linear_combination beta2⁻¹ * hMatchesTorsion + 3 * (X ^ 2 - paired_bounds_of_height_and_growth) * hinv
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, map_add, map_sub, derivation_two_eq_zero,
    derivation_three_eq_zero, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hda, hDeg5, hdn, mul_zero,
    zero_mul, add_zero]
  generalize hY : d X = Y at hdRelation hSecondDerivEq hη ⊢
  subst hdRelation
  subst hV1
  subst hF hOneLeF
  linear_combination heRelation - hη + boundedNormalizedHeight * hSecondDerivEq - ((2 * x - 1) * logBalancedWordCount + 2 * x * (x - 1) * d logBalancedWordCount) * ha

end CyclicIsogenyBounds.V.RatFuncDerivations
