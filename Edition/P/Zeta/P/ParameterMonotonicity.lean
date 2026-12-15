/- Reading edition
Shows the scale lower bound Y ≥ 7 and that the wide-scale and harmonic balance conditions
are monotone, holding at a smaller constant whenever they hold at a larger one.
-/

module
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters

@[expose] public section

noncomputable section

namespace ZetaTheory.Full2.SaturationEstimates.RampProfileFacts

open ZeroEstimates

theorem seven_le_scale_y (sc : InfiniteDepthScaling) : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.weightSum3
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
  exact h7.trans (sc.bounded2 P hP).2

theorem wide_scale_parameters_antitone {c c' : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hcc : c ≤ c') (h : GridParameters c' sc g sc.T) :
    GridParameters c sc g sc.T := by
  obtain ⟨h1, h2, h3, h4, h5, hSixthCondition, h7, hFinalCondition⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hTPowMono : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hcc
  have hBetaTPowMono : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := by
    rcases Nat.eq_zero_or_pos c' with h0 | h0
    · have hc0 : c = 0 := by omega
      rw [hc0, h0]
    · have hTLeBeta : sc.T ≤ g.β := le_trans (le_self_pow₀ hT (by omega)) h3
      have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
      exact pow_le_pow_right₀ hOneLeBetaT hcc
  refine ⟨h1, h2, hTPowMono.trans h3, hBetaTPowMono.trans h4, hBetaTPowMono.trans h5, hSixthCondition, ?_, hFinalCondition⟩
  intro P hP
  obtain ⟨hP1, hP2⟩ := h7 P hP
  refine ⟨hP1, hP2.trans ?_⟩
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos hTPos4 c) hTPowMono
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem harmonicBalance_mono {c c' : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hcc : c ≤ c') (h : ScaleConditions2 c' sc g) : ScaleConditions2 c sc g := by
  obtain ⟨⟨he, hβ⟩, hw⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  exact ⟨⟨he.trans (inv_anti₀ (pow_pos hTPos4 c) (pow_le_pow_right₀ hT hcc)), hβ⟩, wide_scale_parameters_antitone hcc hw⟩

end ZetaTheory.Full2.SaturationEstimates.RampProfileFacts
