/- Reading edition
Derives bounds on the prime range, weighting parameter, depth and logarithmic scale ratios
from the normalization and growth assumptions of infinite depth scaling.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

namespace ZeroEstimates
open AuxiliaryTheory

namespace InfiniteDepthScaling
variable (sc : InfiniteDepthScaling)

theorem primes_nonempty : sc.ω.S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := sc.ω.weightSum3
  rw [h, Finset.sum_empty] at h1
  exact zero_ne_one h1

theorem seven_le_Y : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.primes_nonempty
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
  exact h7.trans (sc.bounded2 P hP).2

theorem lo_le_Y : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.primes_nonempty
  exact (sc.bounded2 P hP).1.trans (sc.bounded2 P hP).2

theorem one_le_log_Y : 1 ≤ Real.log sc.Y := by
  rw [Real.le_log_iff_exp_le (by linarith [sc.seven_le_Y])]
  have := Real.exp_one_lt_d9
  linarith [sc.seven_le_Y]

theorem log_Y_le_T : Real.log sc.Y ≤ sc.T := by
  have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
  have hl := sc.one_le_log_Y
  nlinarith [sc.depthBound2]

theorem n_le_T2 : (sc.n : ℝ) ≤ sc.T := by
  have hn : (0 : ℝ) ≤ sc.n := by positivity
  have hl := sc.one_le_log_Y
  nlinarith [sc.depthBound2]

theorem Lambda_le_Y_sq : sc.ω.Λ ≤ sc.Y ^ 2 := by
  have hScY := sc.seven_le_Y
  have hΛ := sc.ω.lambda_pos2
  have h1 : (1 : ℝ) ≤ (∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ)) / sc.ω.Λ := by
    rw [← sc.ω.weightSum3, Finset.sum_div]
    exact Finset.sum_le_sum fun P hP => sc.ω.hWeightLeLogDiv P hP
  have h2 : sc.ω.Λ ≤ ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) := by
    rw [le_div_iff₀ hΛ, one_mul] at h1
    exact h1
  have h3 : ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) ≤ sc.ω.S.card * Real.log sc.Y := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun P hP => Real.log_le_log ?_ (sc.bounded2 P hP).2
    exact_mod_cast (P.2.pos)
  have h4 : (sc.ω.S.card : ℝ) ≤ sc.Y + 1 := by
    have hc : sc.ω.S.card ≤ (Finset.range (⌊sc.Y⌋₊ + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) ?_ ?_
      · intro P hP
        have hle : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Nat.le_floor hle)
      · intro P _ Q _ h
        exact Subtype.val_injective h
    rw [Finset.card_range] at hc
    have : ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ) ≤ sc.Y + 1 := by
      push_cast
      linarith [Nat.floor_le (show (0 : ℝ) ≤ sc.Y by linarith)]
    exact (by exact_mod_cast hc : (sc.ω.S.card : ℝ) ≤ ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ)).trans this
  have h5 : Real.log sc.Y ≤ sc.Y - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hLogYNonneg : 0 ≤ Real.log sc.Y := by linarith [sc.one_le_log_Y]
  have h7 : (sc.ω.S.card : ℝ) * Real.log sc.Y ≤ (sc.Y + 1) * (sc.Y - 1) :=
    mul_le_mul h4 h5 hLogYNonneg (by linarith)
  nlinarith

theorem twenty_log_ratio_le : 20 * Real.log (sc.G / sc.e) ≤ 2 * sc.T := by
  have hG : 0 < sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
  have hGDivPos : 0 < sc.G / sc.e := div_pos hG sc.tPowInvPos
  have hY : 0 < sc.Y := by linarith [sc.seven_le_Y]
  have h1 : (sc.G / sc.e) ^ 20 ≤ sc.Y ^ 2 := sc.card_le2.trans sc.Lambda_le_Y_sq
  have h2 := Real.log_le_log (pow_pos hGDivPos 20) h1
  rw [Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  linarith [sc.log_Y_le_T]

theorem log_ratio_le_T : Real.log (sc.G / sc.e) ≤ sc.T := by
  have := sc.twenty_log_ratio_le
  have hT : 0 ≤ sc.T := by linarith [sc.hundred_le_T]
  linarith

end InfiniteDepthScaling

theorem log_beta_le_T {c : ℕ} (hc : 1 ≤ c) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (h : ScalingGridBounds c sc g) :
    Real.log g.β ≤ sc.T := by
  obtain ⟨-, hW⟩ := h
  obtain ⟨-, -, hWThird, hlo, -⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTLeTPow : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT (by omega)
  have hβ : (1 : ℝ) ≤ g.β := by linarith
  have hBetaLeMul : g.β ≤ g.β * sc.T := le_mul_of_one_le_right (by linarith) hOneLeT
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hBetaTLePow : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ hOneLeBetaT (by omega)
  have hle : g.β ≤ sc.Y := hBetaLeMul.trans (hBetaTLePow.trans (hlo.trans sc.lo_le_Y))
  exact (Real.log_le_log (by linarith) hle).trans sc.log_Y_le_T

end ZeroEstimates
