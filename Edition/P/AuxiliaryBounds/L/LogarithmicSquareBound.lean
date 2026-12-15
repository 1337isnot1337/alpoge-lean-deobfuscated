/- Reading edition
Shows that log of 1 plus k plus 2 plus q is at most T squared whenever T is at least 100,
k is at most T to the 61, and q is at most T.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.ScaleEstimates6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem log_one_add_sum_le_sq {T k q : ℝ} (hT : 100 ≤ T) (hKNonneg18 : 0 ≤ k) (hk : k ≤ T ^ 61) (hQNonneg2 : 0 ≤ q) (hq : q ≤ T) :
    Real.log (1 + (k + 2 + q)) ≤ T ^ 2 := by
  have hOneLeT : 1 ≤ T := by linarith
  have hTLePowSixtyOne : T ≤ T ^ 61 := le_self_pow₀ hOneLeT (by norm_num)
  have h1 : 1 + (k + 2 + q) ≤ T ^ 62 := by
    have he : T ^ 62 = T * T ^ 61 := by ring
    rw [he]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ T - 1 by linarith) (show (0 : ℝ) ≤ T ^ 61 - T by linarith)]
  have hpos : 0 < 1 + (k + 2 + q) := by linarith
  have hLogTLeT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log (1 + (k + 2 + q)) ≤ Real.log (T ^ 62) := Real.log_le_log hpos h1
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by linarith
    _ ≤ T ^ 2 := by nlinarith

end ZeroEstimates.ScaleEstimates6
