/- Reading edition
Dividing a difference of jet pairings by the jet order q gives a limit equal to the difference
of local pairings. A separate Gram estimate compares two base points in a CAT(0) cone.
-/

module

public import P.Auxiliary.S.ShiftedJetsAndLocalPairings
public import P.Auxiliary.L.LocalPairingsFromShiftedJets

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem Scaling.gram_sub_sqrt_mul_norm_le_gram_sub {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (p p' y y' : X) :
    pairing2 y y' - √(dist p p' ^ 2 + norm2 y ^ 2 - 2 * (pairing2 p' y - pairing2 p y)) * norm2 y' ≤ pairing2 p' y' - pairing2 p y' := by
  have hDistAddLe : dist (p ⊞₂ y) p' ≤ √(dist p p' ^ 2 + norm2 y ^ 2 - 2 * (pairing2 p' y - pairing2 p y)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := inner_add_le_inner_box p' p y
    rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, inner_comm _ p', inner_comm p p']
    linarith
  have h₁ := (inner_sub_le_norm_mul_dist y' _ _).trans (mul_le_mul_of_nonneg_left hDistAddLe (normOf_nonneg y'))
  have h₂ := inner_add_le_inner_box y' p y
  rw [inner_comm y y', inner_comm p' y', inner_comm p y']
  linarith

namespace SaturatedFiltration
variable (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def jetGramDiff (z z' : M.F) (q : ℕ) : ℝ := pairing2 (shiftedJetFiltration z' q) (c.jets g hg q) - pairing2 (shiftedJetFiltration z q) (c.jets g hg q)

theorem tendsto_jetGramDiff_div (z z' : M.F) :
    Tendsto (fun q : ℕ => c.jetGramDiff hg z z' q / q) atTop (𝓝 (c.localPairing g z' - c.localPairing g z)) := by
  simpa only [jetGramDiff, ← sub_div, sub_sub_sub_cancel_right] using (c.tendsto_localPairing hg z').sub (c.tendsto_localPairing hg z)
end SaturatedFiltration

theorem Scaling.le_of_normalized_limits {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (hv : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu hv fun q => div_le_div_of_nonneg_right (h q) q.cast_nonneg

theorem Scaling.tendsto_mul_div (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem Scaling.sqrt_mul_mul_sqrt_mul (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt q.cast_nonneg]

end LocalModels
end AuxiliaryTheory
