/- Reading edition
Proves the scale parameter bundle remains valid when its exponent constant is decreased,
given the base point is at least one.
-/

module

public import P.Zeta.P.ProfileFamilyScaleConditions

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.IndexSize

open ZeroEstimates

theorem scaleParameters_mono {ce c c' : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : ProfileFamilyConstruction.ProfileScaleHypotheses ce c' B x sc h) : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.threshold_le_half
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.hPowLeH
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.hundred_le_T, hs.scaled_linear_term_le_fourth_pow, hs.hLowScale, (pow_le_pow_right₀ hT hc).trans hs.hPowLeH,
    (pow_le_pow_right₀ hOneLeHT hc).trans hs.lamLower, (pow_le_pow_right₀ hOneLeHT hc).trans hs.lambdaLe, hs.lowerBound4, ?_, hs.tauLe,
    hs.hLogBound18, (pow_le_pow_right₀ hOneLeHT hc).trans hs.scaleCondition, (pow_le_pow_right₀ hG hc).trans hs.lambdaLower, hs.eEq, hs.tauLower⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end ZetaTheory.SieveParams.IndexSize
