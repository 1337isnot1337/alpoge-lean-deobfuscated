/- Reading edition
Collects auxiliary limit lemmas for secant estimates in complete CAT(0) spaces and shows
that normalized jet Gram differences converge to the difference of local pairings.
-/

module
public import P.Auxiliary.L.LocalPairingProperties
public import P.Auxiliary.S.SaturatedFamilyJetPairingLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem RealScaling.gram_sub_sqrt_mul_norm_le_gram_sub {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (p p' y y' : X) :
    pairing2 y y' - √(dist p p' ^ 2 + norm2 y ^ 2 - 2 * (pairing2 p' y - pairing2 p y)) * norm2 y' ≤ pairing2 p' y' - pairing2 p y' := by
  have hDistSq : dist (p ⊞₂ y) p' ^ 2 ≤ dist p p' ^ 2 + norm2 y ^ 2 - 2 * (pairing2 p' y - pairing2 p y) := by
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, dist_sq_eq_norm_sq_sub_inner p p', inner_comm (p ⊞₂ y) p', inner_comm p p']; linarith [inner_box_left_of_compatible p' p y]
  have hm := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hDistSq) (normOf_nonneg y')
  linarith [inner_box_left_of_compatible y' p y, inner_sub_le_norm_mul_dist y' (p ⊞₂ y) p', inner_comm y y', inner_comm p y', inner_comm p' y']

namespace SaturatedFiltration
variable (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def jetGramDiff (z z' : M.F) (q : ℕ) : ℝ := pairing2 (shiftedJetFiltration z' q) (c.jets g hg q) - pairing2 (shiftedJetFiltration z q) (c.jets g hg q)

theorem tendsto_jetGramDiff_div (z z' : M.F) :
    Tendsto (fun q : ℕ => c.jetGramDiff hg z z' q / q) atTop (𝓝 (c.localPairing g z' - c.localPairing g z)) := by
  refine ((c.tendsto_localPairing hg z').sub (c.tendsto_localPairing hg z)).congr fun q => by
    rw [jetGramDiff, ← sub_div]; ring_nf
end SaturatedFiltration

theorem RealScaling.le_of_normalized_limits {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (hWitness : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu hWitness fun q => div_le_div_of_nonneg_right (h q) (Nat.cast_nonneg q)

theorem RealScaling.tendsto_mul_div (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) :=
  tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun _ hq =>
    (mul_div_cancel_left₀ a (Nat.cast_ne_zero.2 hq)).symm

theorem RealScaling.sqrt_mul_mul_sqrt_mul (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [show √q * a * (√q * b) = (√q * √q) * (a * b) by ring, Real.mul_self_sqrt (Nat.cast_nonneg _)]

end LocalModels
end AuxiliaryTheory
