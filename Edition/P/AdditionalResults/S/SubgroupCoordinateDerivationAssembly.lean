/- Reading edition
Combines the normalized cubic identity with coordinate nonvanishing to prove that the
derivative in the Legendre parameter of each subgroup coordinate is given by a fixed
polynomial derivation.
-/

import Mathlib
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.S.ShiftedXTranslationSumFormulas
import P.AdditionalResults.A.AffineImageRigidityProof
import P.AdditionalResults.R.RationalFunctionDerivations
import P.AdditionalResults.D.DerivationConstantsAndDifferentiatedCurve

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.V.RatFuncDerivations

open Polynomial

noncomputable section

theorem coordinate_derivation_of_identities (h2b : CyclicIsogenyBounds.V.NormalizedShiftedXCubicIdentity) (h5 : CyclicIsogenyBounds.V.JacobianDropOnSurfaces) : CyclicIsogenyBounds.V.SubgroupCoordinateDerivation := by
  intro SampleDomain _ _ _ l hLowerBound hLamBound2 C _ δ hδ
  have hLogProdQ : l - 1 ≠ 0 := sub_ne_zero.mpr hLamBound2
  have hcard : 0 < Nat.card C := Nat.card_pos
  have hn : (CyclicIsogenyBounds.ord2 l C : SampleDomain) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hBoundD : CyclicIsogenyBounds.Q l C ^ 3 - CyclicIsogenyBounds.R l C ^ 2 ≠ 0 := by
    have h := h5 SampleDomain l hLowerBound hLamBound2 C
    simpa [CyclicIsogenyBounds.HasSecondDerivAtZero, CyclicIsogenyBounds.qVar, CyclicIsogenyBounds.rVar, CyclicIsogenyBounds.isVector_sum_elim] using h
  have hDiscNeZero2 : CyclicIsogenyBounds.R l C ^ 2 - CyclicIsogenyBounds.Q l C ^ 3 ≠ 0 := by
    intro h; apply hBoundD; linear_combination -h
  have hANormalization : 2 * CyclicIsogenyBounds.a l * l * (l - 1) = 1 := by
    rw [CyclicIsogenyBounds.a]; field_simp
  set k1_2 : SampleDomain := (2 * CyclicIsogenyBounds.R l C * δ (CyclicIsogenyBounds.R l C) - 3 * CyclicIsogenyBounds.Q l C ^ 2 * δ (CyclicIsogenyBounds.Q l C)) /
    (6 * (CyclicIsogenyBounds.R l C ^ 2 - CyclicIsogenyBounds.Q l C ^ 3)) with hAFormula
  set k2 : SampleDomain := (2 * CyclicIsogenyBounds.Q l C * δ (CyclicIsogenyBounds.R l C) - 3 * CyclicIsogenyBounds.R l C * δ (CyclicIsogenyBounds.Q l C)) /
    (6 * (CyclicIsogenyBounds.R l C ^ 2 - CyclicIsogenyBounds.Q l C ^ 3)) with hK2Def
  have hQAux4 : δ (CyclicIsogenyBounds.Q l C) = 2 * CyclicIsogenyBounds.Q l C * k1_2 - 2 * CyclicIsogenyBounds.R l C * k2 := by
    rw [hAFormula, hK2Def]; field_simp; ring
  have hCast : δ (CyclicIsogenyBounds.R l C) = 3 * CyclicIsogenyBounds.R l C * k1_2 - 3 * CyclicIsogenyBounds.Q l C ^ 2 * k2 := by
    rw [hAFormula, hK2Def]; field_simp; ring
  set ι := algebraMap SampleDomain (RatFunc SampleDomain) with hι
  have hIotaInj : Function.Injective ι := (algebraMap SampleDomain (RatFunc SampleDomain)).injective
  set x : RatFunc SampleDomain := RatFunc.X with hxDef
  set F := algebraMap SampleDomain[X] (RatFunc SampleDomain) (CyclicIsogenyBounds.f l) with hFDef
  set pairedRowProduct := algebraMap SampleDomain[X] (RatFunc SampleDomain) (derivative (CyclicIsogenyBounds.f l)) with hRewrite16
  set X := CyclicIsogenyBounds.V.weightedPointHeight l C with hLiftEq
  set logBalancedWordCount := CyclicIsogenyBounds.logBalancedWordCount l C with hWordCountDef
  set beta2 : RatFunc SampleDomain := ((CyclicIsogenyBounds.ord2 l C : ℕ) : RatFunc SampleDomain) with hBetaDef2
  have hDx : hxBound3 x = 1 := xDerivation_X
  have hDeltaX : expTwoPiIDeriv δ x = 0 := coeffRatDerivation_X δ
  have hdc : ∀ c : SampleDomain, hxBound3 (ι c) = 0 := xDerivation_const
  have hec : ∀ c : SampleDomain, expTwoPiIDeriv δ (ι c) = ι (δ c) := coeffRatDerivation_const δ
  have hF : F = x * (x - 1) * (x - ι l) := by
    rw [hFDef, CyclicIsogenyBounds.f, map_mul, map_mul, map_sub, map_sub, map_one, RatFunc.algebraMap_X, algebraMap_C_eq]
  have hOneLeF : pairedRowProduct = 3 * x ^ 2 - 2 * (1 + ι l) * x + ι l := by
    rw [hRewrite16, ← xDerivation_algebraMap, ← hFDef, hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hDx, hdc]
    ring
  have hF0 : F ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero ?_
    rw [CyclicIsogenyBounds.f]
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
    simpa using X_sub_C_ne_zero (1 : SampleDomain)
  have hM : ∀ z, CyclicIsogenyBounds.M l z = pairedRowProduct * z + 2 * F * hxBound3 z := by
    intro z; rw [CyclicIsogenyBounds.M, ratFuncDerivative_eq_xDerivation]
  have hV1 : X = x + ι (CyclicIsogenyBounds.p l C) - (pairedRowProduct * logBalancedWordCount + 2 * F * hxBound3 logBalancedWordCount) := by
    rw [← hM]; exact CyclicIsogenyBounds.V.normalized_shiftedX_decomposition_proof SampleDomain l C
  have hV2 : F * hxBound3 X ^ 2 = beta2 * (X ^ 3 - 3 * ι (CyclicIsogenyBounds.Q l C) * X + 2 * ι (CyclicIsogenyBounds.R l C)) := by
    have h := h2b SampleDomain l hLowerBound hLamBound2 C
    rw [CyclicIsogenyBounds.normalized_cubic_eq l C hn, ratFuncDerivative_eq_xDerivation] at h
    simp only [map_add, map_sub, map_mul, map_ofNat, aeval_X, aeval_C, aeval_X_pow] at h
    exact h
  have hNormStep : beta2 = ι (CyclicIsogenyBounds.ord2 l C : SampleDomain) := by rw [hBetaDef2, map_natCast]
  have hBetaNe2 : beta2 ≠ 0 := by
    rw [hNormStep]; exact (map_ne_zero ι).mpr hn
  have hdn : hxBound3 beta2 = 0 := by rw [hNormStep]; exact hdc _
  have hElim2 : expTwoPiIDeriv δ beta2 = 0 := by rw [hNormStep, hec, Derivation.map_natCast, map_zero]
  have heAux : expTwoPiIDeriv δ (ι l) = 1 := by rw [hec, hδ, map_one]
  have ha : 2 * ι (CyclicIsogenyBounds.a l) * ι l * (ι l - 1) = 1 := by
    have h := congrArg ι hANormalization
    simpa only [map_mul, map_sub, map_one, map_ofNat] using h
  have hX1 : hxBound3 X ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := exists_const_of_xDerivation_eq_zero X h0
    have hBaseEq : CyclicIsogenyBounds.M l logBalancedWordCount = ι (CyclicIsogenyBounds.p l C - c) + ι 1 * x := by
      rw [hM, map_sub, map_one]; linear_combination hV1 - hc
    have := (CyclicIsogenyBounds.V.affine_image_rigidity_proof SampleDomain l hLowerBound hLamBound2 logBalancedWordCount _ _ hBaseEq).2.2
    exact one_ne_zero this
  have heq' : expTwoPiIDeriv δ (ι (CyclicIsogenyBounds.Q l C)) = 2 * ι (CyclicIsogenyBounds.Q l C) * ι k1_2 - 2 * ι (CyclicIsogenyBounds.R l C) * ι k2 := by
    rw [hec, hQAux4]; simp only [map_sub, map_mul, map_ofNat]
  have hProductEst : expTwoPiIDeriv δ (ι (CyclicIsogenyBounds.R l C)) = 3 * ι (CyclicIsogenyBounds.R l C) * ι k1_2 - 3 * ι (CyclicIsogenyBounds.Q l C) ^ 2 * ι k2 := by
    rw [hec, hCast]; simp only [map_sub, map_mul, map_ofNat, map_pow]
  have hs1 := pathRayCut hxBound3 (expTwoPiIDeriv δ) x (ι l) (ι (CyclicIsogenyBounds.p l C)) (ι (CyclicIsogenyBounds.Q l C)) (ι (CyclicIsogenyBounds.R l C)) beta2
    (ι (CyclicIsogenyBounds.a l)) (ι k1_2) (ι k2) logBalancedWordCount X F pairedRowProduct xDerivation_X (coeffRatDerivation_X δ) (hdc _) heAux (hdc _)
    heq' (hdc _) hProductEst hdn hElim2 (hdc _) (hdc _) (hdc _)
    (mul_eq_smul_one_of_reverse δ) hF hOneLeF hV1 hV2 hX1 hF0 ha
  obtain ⟨z, hzDef⟩ : ∃ z, z = (expTwoPiIDeriv δ X - (ι k2 * X ^ 2 + ι k1_2 * X - 2 * ι (CyclicIsogenyBounds.Q l C) * ι k2) +
      2 * ι (CyclicIsogenyBounds.a l) * x * (x - 1) * hxBound3 X - ι k2 * F * logBalancedWordCount * hxBound3 X) / (hxBound3 X * F) := ⟨_, rfl⟩
  rw [← hzDef] at hs1
  have hMz : CyclicIsogenyBounds.M l z = ι (k1_2 - k2 * CyclicIsogenyBounds.p l C - 2 * CyclicIsogenyBounds.a l * l) + ι (2 * CyclicIsogenyBounds.a l - k2) * x := by
    rw [hM, hs1]; simp only [map_sub, map_mul, map_ofNat]
  obtain ⟨hZero, hα, hβ⟩ := CyclicIsogenyBounds.V.affine_image_rigidity_proof SampleDomain l hLowerBound hLamBound2 z _ _ hMz
  have hkBound6 : k2 = 2 * CyclicIsogenyBounds.a l := by linear_combination -hβ
  have hkBound5 : k1_2 = 2 * CyclicIsogenyBounds.a l * (CyclicIsogenyBounds.p l C + l) := by linear_combination hα + CyclicIsogenyBounds.p l C * hkBound6
  have hη : expTwoPiIDeriv δ X = (2 * ι (CyclicIsogenyBounds.a l) * X ^ 2 + 2 * ι (CyclicIsogenyBounds.a l) * (ι (CyclicIsogenyBounds.p l C) + ι l) * X -
      2 * ι (CyclicIsogenyBounds.Q l C) * (2 * ι (CyclicIsogenyBounds.a l))) - 2 * ι (CyclicIsogenyBounds.a l) * x * (x - 1) * hxBound3 X +
      2 * ι (CyclicIsogenyBounds.a l) * F * logBalancedWordCount * hxBound3 X := by
    have hTwoPow2 : ι k2 = 2 * ι (CyclicIsogenyBounds.a l) := by rw [hkBound6, map_mul, map_ofNat]
    have hUpper5 : ι k1_2 = 2 * ι (CyclicIsogenyBounds.a l) * (ι (CyclicIsogenyBounds.p l C) + ι l) := by
      rw [hkBound5, map_mul, map_mul, map_add, map_ofNat]
    rw [hZero, eq_comm, div_eq_zero_iff] at hzDef
    rcases hzDef with h | h
    · rw [hUpper5, hTwoPow2] at h; linear_combination h
    · exact absurd h (mul_ne_zero hX1 hF0)
  have hMatchesTorsion := map_torsion_eq_reduced_mul_vec hxBound3 (ι (CyclicIsogenyBounds.Q l C)) (ι (CyclicIsogenyBounds.R l C)) beta2 X F pairedRowProduct
    (by rw [hFDef, hRewrite16, xDerivation_algebraMap]) (hdc _) (hdc _) hdn hV2 hX1
  have hSqrtLe4 := hEstimate21 hxBound3 (expTwoPiIDeriv δ) x (ι l) (ι (CyclicIsogenyBounds.p l C)) (ι (CyclicIsogenyBounds.Q l C)) beta2 (ι (CyclicIsogenyBounds.a l)) logBalancedWordCount X F pairedRowProduct
    xDerivation_X (coeffRatDerivation_X δ) (hdc _) heAux hdn (hdc _) (hdc _) (mul_eq_smul_one_of_reverse δ) hF hOneLeF hV1 hMatchesTorsion hη hBetaNe2 ha
  have hSupPos := hSqrtLe4
  rw [← hM, hec] at hSupPos
  have hConjugateAction : CyclicIsogenyBounds.M l (expTwoPiIDeriv δ logBalancedWordCount + ι (CyclicIsogenyBounds.a l) * (hxBound3 X / beta2 + (X + 3 * x - 2 - ι (CyclicIsogenyBounds.p l C)) * logBalancedWordCount +
      2 * x * (x - 1) * hxBound3 logBalancedWordCount - 1)) =
      ι (δ (CyclicIsogenyBounds.p l C) - CyclicIsogenyBounds.a l * (CyclicIsogenyBounds.p l C ^ 2 + 2 * l * CyclicIsogenyBounds.p l C + l - CyclicIsogenyBounds.Q l C)) + ι 0 * x := by
    rw [hSupPos]; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_zero]
  have hp := (CyclicIsogenyBounds.V.affine_image_rigidity_proof SampleDomain l hLowerBound hLamBound2 _ _ _ hConjugateAction).2.1
  have hDeltaLtP : δ (CyclicIsogenyBounds.p l C) = CyclicIsogenyBounds.a l * (CyclicIsogenyBounds.p l C ^ 2 + 2 * l * CyclicIsogenyBounds.p l C + l - CyclicIsogenyBounds.Q l C) := by
    linear_combination hp
  have hDeltaA : δ (CyclicIsogenyBounds.a l) = -(2 * CyclicIsogenyBounds.a l ^ 2 * (2 * l - 1)) := by
    have h := congrArg δ hANormalization
    have hδ2 : δ (2 : SampleDomain) = 0 := by
      have h2 := δ.map_natCast 2
      rwa [Nat.cast_ofNat] at h2
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hδ, hδ2] at h
    linear_combination (CyclicIsogenyBounds.a l) * h - δ (CyclicIsogenyBounds.a l) * hANormalization
  intro i
  fin_cases i
  · show δ l = MvPolynomial.aeval (CyclicIsogenyBounds.isVector_sum_elim l C) (CyclicIsogenyBounds.D ℤ (CyclicIsogenyBounds.lambdaVar ℤ))
    rw [CyclicIsogenyBounds.D_lambdaVar, map_one, hδ]
  · show δ (CyclicIsogenyBounds.a l) = MvPolynomial.aeval (CyclicIsogenyBounds.isVector_sum_elim l C) (CyclicIsogenyBounds.D ℤ (CyclicIsogenyBounds.aVar ℤ))
    rw [CyclicIsogenyBounds.D_aVar]
    simp [CyclicIsogenyBounds.aVar, CyclicIsogenyBounds.lambdaVar, CyclicIsogenyBounds.isVector_sum_elim, hDeltaA]
  · show δ (CyclicIsogenyBounds.P l C) = MvPolynomial.aeval (CyclicIsogenyBounds.isVector_sum_elim l C) (CyclicIsogenyBounds.D ℤ (CyclicIsogenyBounds.pVar ℤ))
    rw [CyclicIsogenyBounds.D_pVar]
    simp [CyclicIsogenyBounds.aVar, CyclicIsogenyBounds.lambdaVar, CyclicIsogenyBounds.pVar, CyclicIsogenyBounds.qVar, CyclicIsogenyBounds.hFixedCone, CyclicIsogenyBounds.isVector_sum_elim, CyclicIsogenyBounds.P, hDeltaLtP, hδ]
    linear_combination -hANormalization
  · show δ (CyclicIsogenyBounds.Q l C) = MvPolynomial.aeval (CyclicIsogenyBounds.isVector_sum_elim l C) (CyclicIsogenyBounds.D ℤ (CyclicIsogenyBounds.qVar ℤ))
    rw [CyclicIsogenyBounds.D_qVar]
    simp [CyclicIsogenyBounds.aVar, CyclicIsogenyBounds.pVar, CyclicIsogenyBounds.qVar, CyclicIsogenyBounds.rVar, CyclicIsogenyBounds.isVector_sum_elim, CyclicIsogenyBounds.P, hQAux4, hkBound5, hkBound6]
    ring
  · show δ (CyclicIsogenyBounds.R l C) = MvPolynomial.aeval (CyclicIsogenyBounds.isVector_sum_elim l C) (CyclicIsogenyBounds.D ℤ (CyclicIsogenyBounds.rVar ℤ))
    rw [CyclicIsogenyBounds.D_rVar]
    simp [CyclicIsogenyBounds.aVar, CyclicIsogenyBounds.pVar, CyclicIsogenyBounds.qVar, CyclicIsogenyBounds.rVar, CyclicIsogenyBounds.isVector_sum_elim, CyclicIsogenyBounds.P, hCast, hkBound5, hkBound6]
    ring

end

end CyclicIsogenyBounds.V.RatFuncDerivations
