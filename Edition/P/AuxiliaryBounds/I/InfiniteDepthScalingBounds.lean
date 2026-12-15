/- Reading edition
Derives basic consequences of the scaling parameters, including lower bounds on Y, the
depth bounded by T, monotonicity of uniform box bounds, and explicit polynomial power
comparisons for T at least 100.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

namespace ZeroEstimates
open AuxiliaryTheory

namespace ScalingConsequences

theorem lo_le_Y_and_seven_le_Y (sc : InfiniteDepthScaling) : sc.lo ≤ sc.Y ∧ 7 ≤ sc.Y := by
  have hSNonempty : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.weightSum3
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := hSNonempty
  obtain ⟨h1, h2⟩ := sc.bounded2 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
  exact ⟨h1.trans h2, h7.trans h2⟩

theorem n_le_T2 (sc : InfiniteDepthScaling) : (sc.n : ℝ) ≤ sc.T := by
  have hY := (lo_le_Y_and_seven_le_Y sc).2
  have hOneLeLogY : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hn : (0 : ℝ) ≤ sc.n := by positivity
  nlinarith [sc.depthBound2]

theorem defect_eq_sum_eta {β T : ℝ} (hβ : 1 ≤ β) (hT : 0 ≤ T) {m : ℕ} (hm : 1 ≤ m) :
    β * T ^ m ≤ (β * T) ^ m := by
  rw [mul_pow]
  gcongr
  exact le_self_pow₀ hβ (by omega)

theorem mul_pow_le_pow_mul {ω : PrimeWeights2} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.InDyadicRange Y ζ) (hζ : ζ ≤ ζ') : ω.InDyadicRange Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (by gcongr)⟩

theorem power_bounds_of_hundred_le {T : ℝ} (hT : 100 ≤ T) :
    100 * T ≤ T ^ 2 ∧ 1600 * T ≤ T ^ 3 ∧ 10 ^ 6 * T ≤ T ^ 5 ∧ 100 * T ^ 2 ≤ T ^ 20 := by
  have h0 : 0 ≤ T := by linarith
  have h1 : 1 ≤ T := by linarith
  have h2 : 100 * T ≤ T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hT h0
  have h3 : 10 ^ 4 * T ≤ T ^ 3 := by
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 100 by norm_num)
    nlinarith
  refine ⟨h2, by linarith, ?_, ?_⟩
  · have h4 : 100 ≤ T ^ 2 := by nlinarith
    calc 10 ^ 6 * T = 100 * (10 ^ 4 * T) := by ring
      _ ≤ T ^ 2 * T ^ 3 := mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = T ^ 5 := by ring
  · calc 100 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = T ^ 3 := by ring
      _ ≤ T ^ 20 := pow_le_pow_right₀ h1 (by norm_num)

end ScalingConsequences
end ZeroEstimates
