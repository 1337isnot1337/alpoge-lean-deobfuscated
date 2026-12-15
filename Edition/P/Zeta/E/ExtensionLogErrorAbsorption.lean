/- Reading edition
Combines two successive lower bounds and parameter estimates to absorb extension errors
into a quadratic term and a prescribed tolerance.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ExtensionLogEstimates

theorem scaled_main_term_sub_error_le {k σ' Y yNormBound xNormBound NF o ε T M Θ c Pl hw SubmoduleSequence Dg I I' r e₀ : ℝ}
    (hk : 1 ≤ k) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (hErrorNonneg18 : 0 ≤ o) (hOBound4 : o ≤ 1) (hOPowLe : o * T ^ 10 ≤ ε)
    (hYNonneg : 0 ≤ Y) (hYLeUpper : Y ≤ yNormBound) (hUpperLeT : yNormBound ≤ T) (hWidthNonneg : 0 ≤ xNormBound) (hWidthLe2 : xNormBound ≤ T) {xNormBase : ℝ} (hShiftNonneg : 0 ≤ xNormBase) (hShiftLe6 : xNormBase ≤ xNormBound)
    (hMCases : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (hYUpper : yNormBound ≤ 2 * M * Θ) (hPlNonneg2 : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 60 ≤ c) (hw0 : 0 ≤ hw)
    (hNFNonneg : 0 ≤ NF) (hNF : NF ≤ k * (σ' * xNormBound + σ' * o + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (hEZeroNonneg2 : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * SubmoduleSequence - Dg - 2 * Pl - (k * ((σ' * o + 4) + σ' * o) * yNormBound + o * (k * (σ' * (xNormBase + o)))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - k * (3 * (σ' * o) + 10) * Y ≤ I) :
    k * σ' * SubmoduleSequence - Dg - (c * Θ ^ 2 * (M * (hw + k)) / 2 + k * σ' * ε) ≤ I := by
  have hkNonneg : 0 ≤ k := by linarith
  have hSigmaPrimeNonneg : 0 ≤ σ' := by linarith
  have hYCellNonneg : 0 ≤ yNormBound := hYNonneg.trans hYLeUpper
  have hKSigmaGeOne : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le hk hσ
  have hPlCellSumBound : 2 * Pl + 14 * (k * yNormBound) ≤ c * Θ ^ 2 * (M * (hw + k)) / 2 := by
    rcases hMCases with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl hPlNonneg2
      have hY : yNormBound = 0 := le_antisymm (by simpa using hYUpper) hYCellNonneg
      subst hP hY
      simp
    · have hMNonneg : 0 ≤ M := by linarith
      have hThetaNonneg : 0 ≤ Θ := by linarith
      have hThetaLeSq : Θ ≤ Θ ^ 2 := by nlinarith
      have hMLeMThetaSq : M ≤ M * Θ ^ 2 := le_mul_of_one_le_right hMNonneg (by nlinarith)
      have h1 : yNormBound ≤ 2 * (M * Θ ^ 2) := by
        have : M * Θ ≤ M * Θ ^    2 := mul_le_mul_of_nonneg_left hThetaLeSq hMNonneg
        linarith
      have h2 : k * yNormBound ≤ k * (2 * (M * Θ ^ 2)) := mul_le_mul_of_nonneg_left h1 hkNonneg
      have h3 : M * Θ ^ 2 ≤ k     * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) hk
      have h4 : 30 * (k * (M *    Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) / 2 := by
        have : 0 ≤ k * (M * Θ     ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_right hc this
        linarith
      have h5 : 0 ≤ c * Θ ^ 2     * (M * hw) / 2 := by
        have : 0 ≤ c := by linarith
        positivity
      have hHalfBoundSplit : c * Θ ^ 2 * (M * (hw + k)) / 2 = c * (k * (M * Θ ^ 2)) / 2 + c * Θ ^ 2 * (M * hw) / 2 := by ring
      linarith
  have hKSigmaONonneg : 0 ≤ k * σ' * o := by positivity
  have hTGeOne : (1 : ℝ) ≤ T := by linarith
  have hFortyTLeTPowTen : 40 * T ≤ T ^ 10 := by
    have hTPowNineGeHundred : (100 : ℝ) ≤ T ^ 9 := le_trans hT (le_self_pow₀ hTGeOne (by norm_num))
    calc 40 * T ≤ T ^ 9 * T := by nlinarith
      _ = T ^ 10 := by ring
  have hs1 : 5 * (k * σ' * o) * yNormBound ≤ 5 * (k * σ' * o) * T := mul_le_mul_of_nonneg_left hUpperLeT (by positivity)
  have hOProductBound : o * (k * (σ' * (xNormBase + o))) ≤ k * σ' * o * (T + 1) := by
    have : xNormBase + o ≤ T + 1 := by linarith
    have h := mul_le_mul_of_nonneg_left this hKSigmaONonneg
    have e : o * (k * (σ' * (xNormBase + o))) = k * σ' * o * (xNormBase + o) := by ring
    rw [e]; exact h
  have hRYBound : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr (hYLeUpper.trans hUpperLeT) hYNonneg hErrorNonneg18
    have h2 : o * T ≤ k * σ' * o * T := by
      have h := mul_le_mul_of_nonneg_right hKSigmaGeOne (by positivity : 0 ≤ o * T)
      have e : k * σ' * o * T = k * σ' * (o * T) := by ring
      rw [e]; linarith
    linarith
  have hNFAddYBound2 : NF + Y ≤ k * σ' * (2 * T + 5) := by
    have h1 : k * (σ' * xNormBound) ≤ k * σ' * T := by
      have h := mul_le_mul_of_nonneg_left hWidthLe2 (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * xNormBound) = k * σ' * xNormBound := by ring
      rw [e]; exact h
    have h2 : k * (σ' * o) ≤ k * σ' := by
      have h := mul_le_mul_of_nonneg_left hOBound4 (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * o) = k * σ' * o := by ring
      rw [e]; simpa using h
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right hkNonneg hσ
    have h4 : Y ≤ k * σ' * T := by
      have : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) hKSigmaGeOne
      linarith [hYLeUpper.trans hUpperLeT]
    have e1 : k * (σ' * xNormBound + σ' * o + 4) = k * (σ' * xNormBound) + k * (σ' * o) + 4 * k := by ring
    have e2 : k * σ' * (2 * T + 5) = 2 * (k * σ' * T) + 5 * (k * σ') := by ring
    linarith
  have hNFSumMulErrorBound : (NF + Y) * e₀ ≤ 11 * (k * σ' * o) * (2 * T + 5) := by
    have h1 : (NF + Y) * e₀ ≤ (k * σ' * (2 * T + 5)) * (11 * o) :=
      mul_le_mul hNFAddYBound2 he₀ hEZeroNonneg2 (by positivity)
    linarith
  have hHalfErrorSqBound : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ hEZeroNonneg2 he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by nlinarith
    have h3 : o ≤ k * σ' * o := le_mul_of_one_le_left hErrorNonneg18 hKSigmaGeOne
    linarith
  have hTotalErrorBound : 5 * (k * σ' * o) * yNormBound + o * (k * (σ' * (xNormBase + o))) + r * Y + (NF + Y) * e₀ + e₀ ^ 2 / 2 ≤
      k * σ' * ε := by
    have h0 : 30 * T + 117 ≤ T ^ 10 := le_trans (by linarith) hFortyTLeTPowTen
    have h1 : k * σ' * o * (30 * T + 117) ≤ k * σ' * o * T ^ 10 := mul_le_mul_of_nonneg_left h0 hKSigmaONonneg
    have h2 : k * σ' * o * T ^ 10 ≤ k * σ' * ε := by
      have : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left hOPowLe (by positivity)
      linarith [this]
    have hKSigmaOTNonneg : 0 ≤ k * σ' * o * T := by positivity
    linarith
  have hScaledYLeCellSum : k * (3 * (σ' * o) + 10) * Y ≤ 3 * (k * σ' * o) * yNormBound + 10 * (k * yNormBound) := by
    have : k * (3 * (σ' * o) + 10) * Y ≤ k * (3 * (σ' * o) + 10) * yNormBound :=
      mul_le_mul_of_nonneg_left hYLeUpper (by positivity)
    have e : k * (3 * (σ' * o) + 10) * yNormBound = 3 * (k * σ' * o) * yNormBound + 10 * (k * yNormBound) := by ring
    linarith
  have hCellProductExpand : k * ((σ' * o + 4) + σ' * o) * yNormBound = 2 * (k * σ' * o) * yNormBound + 4 * (k * yNormBound) := by ring
  linarith

end ZetaTheory.IsAdmissibleZeta.ExtensionLogEstimates
