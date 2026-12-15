/- Reading edition
Integrates absolute projections of finitely many plane vectors over a half-turn to recover
twice their total length, then compares total edge length with the half-support integral
of a bounded set.
-/

module

public import P.Auxiliary.S.SupportFunctionAngularIntegrals

@[expose] public section

open Finset Real
noncomputable section
namespace AuxiliaryTheory.FourPointObstruction.PlanarSupportGeometry
open PlanarValuation PlanarValuation.SupportFunction

private theorem exists_scaled_projection (f : EuclideanPlane →L[ℝ] ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ ∀ p, f p = r * directionalProjection θ p := by
  set z : ℂ := ⟨f (EuclideanSpace.single 0 1), f (EuclideanSpace.single 1 1)⟩
  refine ⟨‖z‖, z.arg, norm_nonneg _, fun p => ?_⟩
  have hp : p = p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have h0 : ‖z‖ * cos z.arg = f (EuclideanSpace.single 0 1) := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = f (EuclideanSpace.single 1 1) := Complex.norm_mul_sin_arg z
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, directionalProjection, ← h0, ← h1]
  ring

theorem mem_convex_hull_of_projection_le {K : Set EuclideanPlane} (hK : K.Finite) {p : EuclideanPlane}
    (h : ∀ θ, ∃ q ∈ K, directionalProjection θ p ≤ directionalProjection θ q) : p ∈ convexHull ℝ K := by
  by_contra hp
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ K)
    (hK.isCompact_convexHull ℝ).isClosed hp
  obtain ⟨r, θ, hr, hf⟩ := exists_scaled_projection f
  obtain ⟨q, hq, hpq⟩ := h θ
  have hq' := hfu q (subset_convexHull ℝ K hq)
  rw [hf] at hq' hu
  nlinarith [mul_le_mul_of_nonneg_left hpq hr]

theorem continuous_sum_abs_projection (n : ℕ) (e : ℕ → EuclideanPlane) :
    Continuous fun θ => ∑ i ∈ range n, |directionalProjection θ (e i)| :=
  continuous_finsetSum _ fun i _ => (continuous_projection_angle (e i)).abs

theorem integral_sum_abs_projection (n : ℕ) (e : ℕ → EuclideanPlane) :
    ∫ θ in (0 : ℝ)..0 + π, ∑ i ∈ range n, |directionalProjection θ (e i)| = 2 * ∑ i ∈ range n, ‖e i‖ := by
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_projection_angle (e i)).abs.intervalIntegrable _ _, mul_sum]
  exact sum_congr rfl fun i _ => integral_abs_projection_half_period (e i) 0

theorem continuous_width {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) :
    Continuous fun θ => supportFunction K θ + supportFunction K (θ + π) :=
  (continuous_supportFun hK).add ((continuous_supportFun hK).comp (continuous_id.add continuous_const))

theorem sum_norm_le_of_projection_bound {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) {n : ℕ}
    {e : ℕ → EuclideanPlane} (h : ∀ φ, ∑ i ∈ range n, |directionalProjection φ (e i)| ≤ 2 * (supportFunction K φ + supportFunction K (φ + π))) :
    ∑ i ∈ range n, ‖e i‖ ≤ 2 * halfSupportIntegral2 K := by
  have hi := interval_integral_mono_of_continuous (by positivity : (0 : ℝ) ≤ 0 + π) (continuous_sum_abs_projection n e)
    (continuous_const.mul (continuous_width hK)) fun φ _ => h φ
  simp only [Pi.mul_apply] at hi
  rw [integral_sum_abs_projection, intervalIntegral.integral_const_mul, ← twice_half_support_eq_width_integral hK] at hi
  linarith

theorem support_integral_le_of_width_bound {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) {n : ℕ}
    {e : ℕ → EuclideanPlane} {δ : ℝ}
    (h : ∀ φ, 2 * (supportFunction K φ + supportFunction K (φ + π)) ≤ ∑ i ∈ range n, |directionalProjection φ (e i)| + δ) :
    2 * halfSupportIntegral2 K ≤ ∑ i ∈ range n, ‖e i‖ + π * δ / 2 := by
  have hi := interval_integral_mono_of_continuous (by positivity : (0 : ℝ) ≤ 0 + π)
    (continuous_const.mul (continuous_width hK))
    ((continuous_sum_abs_projection n e).add continuous_const) fun φ _ => h φ
  simp only [Pi.mul_apply, Pi.add_apply] at hi
  rw [intervalIntegral.integral_const_mul, ← twice_half_support_eq_width_integral hK, intervalIntegral.integral_add
    ((continuous_sum_abs_projection n e).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_sum_abs_projection, intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith

end AuxiliaryTheory.FourPointObstruction.PlanarSupportGeometry
