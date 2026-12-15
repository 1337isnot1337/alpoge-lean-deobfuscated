/- Reading edition
Combines many explicit real estimates on norms, profiles and error terms to deduce a final
lower bound for an inner product quantity I in terms of scale parameters.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.InnerBoundArithmetic

theorem le_of_sq_le_sq_of_nonneg4 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem inner_lower_bound_assembly {k σ' Y yNormBound xNormBound xNormBase xZeroBound NF o ε T M Θ c Pl lo hi ϖ q g SubmoduleSequence Dg I I' r e₀ : ℝ}
    (hk : 3 ≤ k) (hKBound15 : k ≤ T) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (hErrorNonneg18 : 0 ≤ o) (hOBound4 : o ≤ 1) (hOTPowLeEps : o * T ^ 10 ≤ ε)
    (hYNonneg : 0 ≤ Y) (hYLeBound : Y ≤ yNormBound) (hYBoundLeT : yNormBound ≤ T) (hXBoundNonneg : 0 ≤ xNormBound) (hXBoundLeT2 : xNormBound ≤ T) (hXNonneg6 : 0 ≤ xNormBase) (hXLeBound : xNormBase ≤ xNormBound)
    (hXZeroBoundNonneg : 0 ≤ xZeroBound) (hXZeroBoundLeT : xZeroBound ≤ T)
    (hMZeroOrOneLe : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (hYBoundSqLe : yNormBound ^ 2 ≤ 2 * M * Θ) (hPlNonneg : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 200 ≤ c) (hVarpiNonneg2 : 0 ≤ ϖ) (hOneLeLo : 1 ≤ lo) (hLoLeHi2 : lo ≤ hi) (hFourLoLeKSigma : 4 * lo ≤ k * σ')
    (hq : q = √M * Θ * ϖ) (hg0 : 0 ≤ g) (hGLeO : g ≤ o)
    (hNFNonneg : 0 ≤ NF) (hNF : NF ≤ k * (σ' * xNormBound + σ' * o + 4) + (lo * xZeroBound + lo * g + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (hEZeroNonneg : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * SubmoduleSequence - Dg - 2 * Pl -
        ((((k + 1) * (σ' * o + 4 + lo * g) + k * σ' * o + lo * (q + o)) * yNormBound) +
          o * (k * (σ' * (xNormBase + o)) + lo * (xZeroBound + q + o))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - (k * (3 * (σ' * o) + 10) + (3 * (lo * g) + 10)) * Y ≤ I) :
    k * σ' * SubmoduleSequence - Dg - (c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 + k * σ' * ε) ≤ I := by
  have hkNonneg : 0 ≤ k := by linarith
  have hSigmaPrimeNonneg : 0 ≤ σ' := by linarith
  have hYCellNonneg : 0 ≤ yNormBound := hYNonneg.trans hYLeBound
  have hOneLeKSigma : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le (by linarith) hσ
  have hLoNonneg : 0 ≤ lo := by linarith
  have hK0 : 0 ≤ k * σ' := by linarith
  have hU : 0 ≤ k * σ' * o := mul_nonneg hK0 hErrorNonneg18
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hYLeT : Y ≤ T := hYLeBound.trans hYBoundLeT
  have hCombinedSumBound : 2 * Pl + 14 * (k + 1) * yNormBound + lo * q * yNormBound + o * (lo * q) ≤
      c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 := by
    rcases hMZeroOrOneLe with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl hPlNonneg
      have hY : yNormBound = 0 :=
        le_antisymm (le_of_sq_le_sq_of_nonneg4 hYCellNonneg le_rfl (by linarith [hYBoundSqLe])) hYCellNonneg
      have hq' : q = 0 := by simp [hq]
      rw [hP, hY, hq']
      simp
    · have hMNonneg : 0 ≤ M := by linarith
      have hThetaNonneg : 0 ≤ Θ := by linarith
      have hs0 : 0 ≤ √M := Real.sqrt_nonneg _
      have hss : √M ^ 2 = M :=    Real.sq_sqrt hMNonneg
      have hOneLeSqrtM : 1 ≤ √M := Real.one_le_sqrt.mpr hM
      have hs1 : √M ≤ M := by
        calc √M ≤ √M * √M := le_mul_of_one_le_right hs0 hOneLeSqrtM
          _ = M := Real.mul_self_sqrt hMNonneg
      have hThetaLeSq : Θ ≤ Θ ^ 2 := le_self_pow₀ hΘ (by norm_num)
      have hqNonneg : 0 ≤ q := by rw [hq]; exact mul_nonneg (mul_nonneg hs0 hThetaNonneg) hVarpiNonneg2
      have hOneLeMTheta : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM hΘ
      have hUpperLeTheta : yNormBound ≤ 2 * M * Θ := by
        rcases le_total yNormBound 1 with h | h
        · linarith
        · have : yNormBound ≤ yNormBound ^ 2 := le_self_pow₀ h (by norm_num)
          linarith
      have hqLeMThetaSqVarpi : q ≤ M * Θ ^  2 * ϖ := by
        have h1 : √M * Θ ≤ M *    Θ ^ 2 := mul_le_mul hs1 hThetaLeSq hThetaNonneg hMNonneg
        rw [hq]
        exact mul_le_mul_of_nonneg_right h1 hVarpiNonneg2
      have hV0 : 0 ≤ M * Θ ^ 2    * ϖ := by positivity
      have hQUpperBound : q * yNormBound ≤ 2 * (M * Θ ^ 2 * ϖ) := by
        have hsq : (q * yNormBound) ^ 2 ≤ (2 * (M * Θ ^ 2 * ϖ)) ^ 2 := by
          have e : (q * yNormBound) ^ 2 = M * Θ ^ 2 * ϖ ^ 2 * yNormBound ^ 2 := by
            calc (q * yNormBound) ^ 2 = √M ^ 2 * Θ ^ 2 * ϖ ^ 2 * yNormBound ^ 2 := by rw [hq]; ring
              _ = M * Θ ^ 2 *     ϖ ^ 2 * yNormBound ^ 2 := by rw [hss]
          rw [e]
          have h1 : M * Θ ^ 2     * ϖ ^ 2 * yNormBound ^ 2 ≤ M * Θ ^ 2 * ϖ ^ 2 * (2 * M * Θ) :=
            mul_le_mul_of_nonneg_left hYBoundSqLe (by positivity)
          have hThetaLeTwiceSq : Θ ≤ 2 * Θ ^ 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_left hThetaLeTwiceSq (by positivity : 0 ≤ 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2))
          have e2 : M * Θ ^ 2     * ϖ ^ 2 * (2 * M * Θ) = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * Θ := by ring
          have hTwiceMThetaSqVarpiSqEq : (2 * (M * Θ ^ 2 * ϖ)) ^ 2 = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * (2 * Θ ^ 2) := by ring
          rw [hTwiceMThetaSqVarpiSqEq]
          linarith
        exact le_of_sq_le_sq_of_nonneg4             (mul_nonneg hqNonneg hYCellNonneg) (by linarith) hsq
      have hLoQLeHiMThetaSqVarpi : lo * q ≤ hi  * (M * Θ ^ 2 * ϖ) := mul_le_mul hLoLeHi2 hqLeMThetaSqVarpi hqNonneg (by linarith)
      have hLoQUpperBound : lo * (q *    yNormBound) ≤ hi * (2 * (M * Θ ^ 2 * ϖ)) :=
        mul_le_mul hLoLeHi2 hQUpperBound (mul_nonneg hqNonneg hYCellNonneg) (by linarith)
      have hoMulLoQLeLoQ : o * (lo * q) ≤ lo * q := mul_le_of_le_one_left (mul_nonneg hLoNonneg hqNonneg) hOBound4
      have hSuccKUpperBound : (k + 1) * yNormBound ≤ (2 * k) * (2 * M * Θ) := mul_le_mul (by linarith) hUpperLeTheta hYCellNonneg (by linarith)
      have hMThetaLeMThetaSq : M * Θ ≤ M *  Θ ^ 2 := mul_le_mul_of_nonneg_left hThetaLeSq hMNonneg
      have hKThetaLeSq : k * (M * Θ)  ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left hMThetaLeMThetaSq hkNonneg
      have hKMThetaSqNonneg : 0 ≤ k * (M * Θ ^ 2) := by positivity
      have hMLeKMThetaSq : M ≤ k * (M * Θ ^ 2) := by
        have h1 : M ≤ M * Θ ^     2 := le_mul_of_one_le_right hMNonneg (by linarith)
        have h2 : M * Θ ^ 2 ≤     k * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) (by linarith)
        linarith
      have hcMulKMThetaSq := mul_le_mul_of_nonneg_right hc hKMThetaSqNonneg
      have hHiMThetaSqVarpiNonneg : 0 ≤ hi * (M  * Θ ^ 2 * ϖ) := mul_nonneg (by linarith) hV0
      have hcMulHiMThetaSqVarpi := mul_le_mul_of_nonneg_right hc hHiMThetaSqVarpiNonneg
      have hHalfSumSplit : c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 =
          c * (k * (M * Θ ^ 2))   / 2 + c * (hi * (M * Θ ^ 2 * ϖ)) / 2 := by ring
      have hLoQYCellAssoc : lo * q * yNormBound = lo * (q * yNormBound) := by ring
      rw [hHalfSumSplit, hLoQYCellAssoc]
      linarith
  have hLoLeQuarter : lo ≤ k * σ' / 4 := by linarith
  have hLoOLeQuarter : lo * o ≤ k * σ' * o / 4 := by
    have := mul_le_mul_of_nonneg_right hLoLeQuarter hErrorNonneg18
    linarith
  have hlg : lo * g ≤ k * σ' * o / 4 := le_trans (mul_le_mul_of_nonneg_left hGLeO hLoNonneg) hLoOLeQuarter
  have hLoGNonneg : 0 ≤ lo * g := mul_nonneg hLoNonneg hg0
  have hkAddOneLeTwoK : k + 1 ≤ 2 * k := by linarith
  have hSuccKLeTwoT : k + 1 ≤ 2 * T := by linarith
  have hA1 : (k + 1) * (σ' * o) ≤ 2 * (k * σ' * o) := by
    have := mul_le_mul_of_nonneg_right hkAddOneLeTwoK (mul_nonneg hSigmaPrimeNonneg hErrorNonneg18)
    linarith
  have hA2 : (k + 1) * (lo * g) ≤ (2 * T) * (k * σ' * o / 4) := mul_le_mul hSuccKLeTwoT hlg hLoGNonneg (by linarith)
  have hS1 : (k + 1) * (σ' * o + lo * g) * yNormBound ≤ (2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4)) * T := by
    have h : (k + 1) * (σ' * o + lo * g) ≤ 2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4) := by
      have e : (k + 1) * (σ' * o + lo * g) = (k + 1) * (σ' * o) + (k + 1) * (lo * g) := by ring
      linarith
    exact mul_le_mul h hYBoundLeT hYCellNonneg (by positivity)
  have hS2 : k * σ' * o * yNormBound ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left hYBoundLeT hU
  have hLoOYCellBound : lo * o * yNormBound ≤ k * σ' * o / 4 * T := mul_le_mul hLoOLeQuarter hYBoundLeT hYCellNonneg (by positivity)
  have hSigmaProductBound : k * σ' * o * (xNormBase + o) ≤ k * σ' * o * (T + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hU
  have hLoOSumBound : lo * o * (xZeroBound + o) ≤ k * σ' * o / 4 * (T + 1) :=
    mul_le_mul hLoOLeQuarter (by linarith) (by linarith) (by positivity)
  have hoLeKSigmaO : o ≤ k * σ' * o := le_mul_of_one_le_left hErrorNonneg18 hOneLeKSigma
  have hrYLeKSigmaOT : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr hYLeT hYNonneg hErrorNonneg18
    have h2 : o * T ≤ k * σ' * o * T := mul_le_mul_of_nonneg_right hoLeKSigmaO (by linarith)
    linarith
  have hNFAddYBound : NF + Y ≤ k * σ' * (3 * T + 10) := by
    have h1 : k * σ' * xNormBound ≤ k * σ' * T := mul_le_mul_of_nonneg_left hXBoundLeT2 hK0
    have h2 : k * σ' * o ≤ k * σ' := mul_le_of_le_one_right hK0 hOBound4
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right hkNonneg hσ
    have h4 : lo * xZeroBound ≤ k * σ' / 4 * T := mul_le_mul hLoLeQuarter hXZeroBoundLeT hXZeroBoundNonneg (by positivity)
    have h5 : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) hOneLeKSigma
    have e1 : k * (σ' * xNormBound + σ' * o + 4) = k * σ' * xNormBound + k * σ' * o + 4 * k := by ring
    linarith
  have hNFAddYMulErrorBound : (NF + Y) * e₀ ≤ k * σ' * (3 * T + 10) * (11 * o) :=
    mul_le_mul hNFAddYBound he₀ hEZeroNonneg (by positivity)
  have hHalfErrorSqBound : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ hEZeroNonneg he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by
      have h3 : o * o ≤ o := mul_le_of_le_one_left hErrorNonneg18 hOBound4
      have e : (11 * o) ^ 2 = 121 * (o * o) := by ring
      linarith
    linarith
  have hSigmaOYLe : k * σ' * o * Y ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left hYLeT hU
  have hLoGYBound : lo * g * Y ≤ k * σ' * o / 4 * T := mul_le_mul hlg hYLeT hYNonneg (by positivity)
  have hSuccKYLe : (k + 1) * Y ≤ (k + 1) * yNormBound := mul_le_mul_of_nonneg_left hYLeBound (by linarith)
  have hLinearLeTSq : 43 * T + 173 ≤ T ^ 2 := by
    have h1 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
    have e : T ^ 2 = T * T := by ring
    linarith
  have hTwoLeTEighth : (2 : ℝ) ≤ T ^ 8 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ hOneLeT (by norm_num)))
  have hTwiceTSqLeTTenth : 2 * T ^ 2 ≤ T ^ 10 := by
    calc 2 * T ^ 2 ≤ T ^ 8 * T ^ 2 := mul_le_mul_of_nonneg_right hTwoLeTEighth (sq_nonneg T)
      _ = T ^ 10 := by ring
  have hFirstMulBound := mul_le_mul_of_nonneg_left hLinearLeTSq hU
  have hSecondMulBound := mul_le_mul_of_nonneg_left hTwiceTSqLeTTenth hU
  have hKSigmaOTPowLeKSigmaEps : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left hOTPowLeEps hK0
  have hUT : 0 ≤ k * σ' * o * T := by positivity
  linarith [hI', hI, hCombinedSumBound, hS1, hS2, hLoOYCellBound, hSigmaProductBound, hLoOSumBound, hrYLeKSigmaOT, hNFAddYMulErrorBound, hHalfErrorSqBound, hSigmaOYLe, hLoGYBound, hSuccKYLe, hFirstMulBound, hSecondMulBound, hKSigmaOTPowLeKSigmaEps]

end ZetaTheory.IsAdmissibleZeta.InnerBoundArithmetic
