/- Reading edition
Combines bounds on two contributions using a small lower scale and controls a weighted
tail term by the ambient parameter.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.CombinedScaleBounds

theorem nf_le_of_parameter_bounds {k σ' leadTerm xZeroBound o g lo T NF : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ') (hT : 0 ≤ T) (hRootBound5 : leadTerm ≤ T) (hCorrNonneg : 0 ≤ xZeroBound)
    (hCorrLeT : xZeroBound ≤ T) (ho : o ≤ 1) (hg0 : 0 ≤ g) (hg : g ≤ 1) (hLoNonneg : 0 ≤ lo) (hlo : lo ≤ k * σ' / 4)
    (hNF : NF ≤ k * (σ' * leadTerm + σ' * o + 4) + (lo * xZeroBound + lo * g + 4)) :
    NF ≤ (2 * k + 2) * (σ' * T + σ' + 4) := by
  have e1 : σ' * leadTerm + σ' * o + 4 ≤ σ' * T + σ' + 4 := by nlinarith
  have hKMulBound : k * (σ' * leadTerm + σ' * o + 4) ≤ k * (σ' * T + σ' + 4) := mul_le_mul_of_nonneg_left e1 hk
  have e2 : lo * xZeroBound ≤ k * σ' / 4 * T := mul_le_mul hlo hCorrLeT hCorrNonneg (by positivity)
  have hLoMulGLeLo : lo * g ≤ lo := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg hk hσ) hT, mul_nonneg hσ hT, mul_nonneg hk hσ]

theorem add_le_of_lower_scale_le_quarter {k σ' lo G a b : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ') (hG : 0 ≤ G) (hlo : lo ≤ k * σ' / 4)
    (ha : a ≤ k * (σ' * G)) (hb : b ≤ lo * G) : a + b ≤ (2 * k + 2) * (σ' * G) := by
  have h3 : lo * G ≤ k * σ' / 4 * G := mul_le_mul_of_nonneg_right hlo hG
  nlinarith [mul_nonneg (mul_nonneg hk hσ) hG, mul_nonneg hσ hG]

theorem lower_tail_factor_le_two_div_pow {o k T l Λ : ℝ} (hk : 0 ≤ k) (hKBound15 : k + 1 ≤ T) (hLengthNonneg : 0 ≤ l) (hl : l ≤ 1 + T) (hΛ : 0 < Λ) :
    o + (k + 2) ^ 2 * l / Λ ≤ o + (T + 1) ^ 2 * (1 + T) / Λ := by
  have h1 : (k + 2) ^ 2 ≤ (T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (k + 2) ^ 2 * l ≤ (T + 1) ^ 2 * (1 + T) := mul_le_mul h1 hl hLengthNonneg (by positivity)
  have h3 := div_le_div_of_nonneg_right h2 hΛ.le
  linarith

end ZetaTheory.IsAdmissibleZeta.CombinedScaleBounds
