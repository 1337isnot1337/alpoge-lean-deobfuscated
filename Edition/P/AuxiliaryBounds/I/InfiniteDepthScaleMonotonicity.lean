/- Reading edition
Proves that the Y parameter of an infinite-depth scaling is nonnegative, using a nonempty
prime support. Also shows that the admissible-scale predicate is antitone in its integer
constant.
-/

module
public import P.AuxiliaryBounds.L.LevelDataCopySumsAndScales

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem InfiniteDepthScaling.hYNonneg3 (sc : InfiniteDepthScaling) : 0 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.weightSum3
    rw [h0, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h2 := (sc.bounded2 P hP).2
  have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

namespace LevelData

theorem AdmissibleScale.mono {L : LevelData} {c c' : ℕ} (hcc : c ≤ c') {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Lp : ℕ} {t : TowerConstants2 g Lp}
    {G₀ e₀ ε₀ : ℝ} (h : L.AdmissibleScale c' sc g t G₀ e₀ ε₀) : L.AdmissibleScale c sc g t G₀ e₀ ε₀ := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPowLe : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hOneLeT hcc
  obtain ⟨⟨he, hτ⟩, hK, hWidthBound, hβ, hlo, hΛ, hfl, hWidthAux, hY⟩ := h.compat13
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hβ
  have hOneLeBetaMulT : 1 ≤ g.β * sc.T := by nlinarith
  have hBetaTPowLe : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hOneLeBetaMulT hcc
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) hTPowLe
  refine { h with
    compat13 := ⟨⟨le_trans he hinv, hτ⟩, hK, hWidthBound, le_trans hTPowLe hβ, le_trans hBetaTPowLe hlo, le_trans hBetaTPowLe hΛ, hfl,
      ?_, hY⟩
    hPowerLower5 := le_trans hTPowLe h.hPowerLower5
    hScaleLeModulusPow := le_trans (mul_le_mul_of_nonneg_left hBetaTPowLe (pow_nonneg sc.hYNonneg3 _)) h.hScaleLeModulusPow }
  intro P hP
  obtain ⟨h1, h2⟩ := hWidthAux P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end LevelData
end ZeroEstimates
