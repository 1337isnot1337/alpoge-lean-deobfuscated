/- Reading edition
Computes integrals of directional projections over angle intervals, evaluates half-period
integrals of maxima of two projections via a sine phase form, and compares half-support
integrals under pointwise support inequalities.
-/

module

public import P.Auxiliary.P.PlanarSupportFunctionBasics

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SupportFunction

private theorem intervalIntegrable2 {K : Set EuclideanPlane} (hK : IsBounded K) (a b : ℝ) :
    IntervalIntegrable (supportFunction K) MeasureTheory.volume a b :=
  (continuous_supportFun hK).intervalIntegrable a b

theorem interval_integral_mono_of_continuous {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) :
    ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem interval_integral_congr_on_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr (Set.uIcc_of_le hab ▸ h)

theorem const_mul_length_le_integral {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using interval_integral_mono_of_continuous hab continuous_const hf h

theorem integral_directional_projection (p : EuclideanPlane) (a b : ℝ) :
    ∫ θ in a..b, directionalProjection θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  simp only [directionalProjection]
  rw [integral_add (intervalIntegrable_cos.const_mul _) (intervalIntegrable_sin.const_mul _)]
  simp only [integral_const_mul, integral_cos, integral_sin]

theorem integral_projection_full_period (p : EuclideanPlane) : ∫ θ in (0 : ℝ)..2 * π, directionalProjection θ p = 0 := by
  simp [integral_directional_projection]

theorem integral_projection_zero_pi (p : EuclideanPlane) : ∫ θ in (0 : ℝ)..π, directionalProjection θ p = 2 * p 1 := by
  rw [integral_directional_projection]; norm_num; ring

theorem integral_projection_pi_two_pi (p : EuclideanPlane) : ∫ θ in π..2 * π, directionalProjection θ p = -(2 * p 1) := by
  rw [integral_directional_projection]; norm_num; ring

theorem exists_projection_sine_phase (d : EuclideanPlane) : ∃ φ : ℝ, ∀ θ, directionalProjection θ d = ‖d‖ * sin (θ - φ) := by
  have hz : ‖(⟨d 1, -d 0⟩ : ℂ)‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, plane_norm_eq_sqrt]; ring_nf
  refine ⟨Complex.arg ⟨d 1, -d 0⟩, fun θ => ?_⟩
  have h1 := Complex.norm_mul_cos_arg ⟨d 1, -d 0⟩
  have h2 := Complex.norm_mul_sin_arg ⟨d 1, -d 0⟩
  rw [hz] at h1 h2
  rw [sin_sub, directionalProjection]
  linear_combination -(sin θ) * h1 + cos θ * h2

theorem integral_abs_projection_half_period (d : EuclideanPlane) (a : ℝ) : ∫ θ in a..a + π, |directionalProjection θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := exists_projection_sine_phase d
  have hper : Function.Periodic (fun θ => |directionalProjection θ d|) π := fun θ => by simp [directional_projection_add_pi]
  rw [hper.intervalIntegral_add_eq a φ, interval_integral_congr_on_Icc (le_add_of_nonneg_right pi_pos.le)
    (g := fun θ => ‖d‖ * sin (θ - φ)) fun θ hθ => by
      rw [hφ, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])))],
    integral_const_mul, integral_comp_sub_right sin]
  simp [integral_sin]; ring

theorem integral_max_projection_half_period (p q : EuclideanPlane) (a : ℝ) :
    ∫ θ in a..a + π, max (directionalProjection θ p) (directionalProjection θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have h : ∀ θ, max (directionalProjection θ p) (directionalProjection θ q) =
      (directionalProjection θ (p + q) + |directionalProjection θ (p - q)|) / 2 := fun θ => by
    rw [directional_projection_add, directional_projection_sub]; grind
  simp only [h]
  rw [integral_div, integral_add ((continuous_projection_angle _).intervalIntegrable _ _)
    ((continuous_projection_angle _).abs.intervalIntegrable _ _), integral_directional_projection, integral_abs_projection_half_period,
    dist_eq_norm]
  simp [sin_add_pi, cos_add_pi]; ring

theorem integral_max_projection_full_period (p q : EuclideanPlane) :
    ∫ θ in (0 : ℝ)..2 * π, max (directionalProjection θ p) (directionalProjection θ q) = 2 * dist p q := by
  have hc := ((continuous_projection_angle p).max (continuous_projection_angle q)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have h0 := integral_max_projection_half_period p q 0
  have h1 := integral_max_projection_half_period p q π
  rw [zero_add] at h0
  rw [← two_mul] at h1
  rw [← integral_add_adjacent_intervals (hc 0 π) (hc π (2 * π)), h0, h1]
  simp; ring

theorem twice_half_support_split {K : Set EuclideanPlane} (hK : IsBounded K) (a : ℝ) :
    2 * halfSupportIntegral2 K = (∫ θ in a..a + π, supportFunction K θ) + ∫ θ in a + π..a + π + π, supportFunction K θ := by
  rw [integral_add_adjacent_intervals (intervalIntegrable2 hK _ _) (intervalIntegrable2 hK _ _),
    add_assoc, ← two_mul, ← (support_periodic K).intervalIntegral_add_eq 0 a, zero_add, halfSupportIntegral2]
  ring

theorem twice_half_support_eq_width_integral {K : Set EuclideanPlane} (hK : IsBounded K) :
    2 * halfSupportIntegral2 K = ∫ θ in (0 : ℝ)..0 + π, (supportFunction K θ + supportFunction K (θ + π)) := by
  have hc := continuous_supportFun hK
  rw [integral_add (g := fun θ => supportFunction K (θ + π)) (intervalIntegrable2 hK _ _)
    ((hc.comp (continuous_add_const π)).intervalIntegrable _ _),
    integral_comp_add_right (supportFunction K), twice_half_support_split hK 0]

theorem half_support_le_of_projection_error {K K' : Set EuclideanPlane} (hK : IsBounded K) (hK' : IsBounded K') (p : EuclideanPlane)
    (δ : ℝ) (h : ∀ θ, supportFunction K θ ≤ supportFunction K' θ + directionalProjection θ p + δ) : halfSupportIntegral2 K ≤ halfSupportIntegral2 K' + π * δ := by
  have hd := (continuous_projection_angle p).intervalIntegrable (μ := MeasureTheory.volume)
  have := interval_integral_mono_of_continuous (a := 0) (b := 2 * π) (by positivity) (continuous_supportFun hK)
    (((continuous_supportFun hK').add (continuous_projection_angle p)).add continuous_const) fun θ _ => h θ
  simp only [Pi.add_apply] at this
  rw [integral_add ((intervalIntegrable2 hK' _ _).add (hd _ _)) intervalIntegrable_const,
    integral_add (intervalIntegrable2 hK' _ _) (hd _ _), integral_projection_full_period, integral_const] at this
  simp only [halfSupportIntegral2, smul_eq_mul] at this ⊢
  linarith

theorem half_support_sub_le_of_support_sub_le {A B C D : Set EuclideanPlane} (hA : IsBounded A) (hB : IsBounded B)
    (hC : IsBounded C) (hD : IsBounded D) (h : ∀ θ, supportFunction A θ - supportFunction B θ ≤ supportFunction C θ - supportFunction D θ) :
    halfSupportIntegral2 A - halfSupportIntegral2 B ≤ halfSupportIntegral2 C - halfSupportIntegral2 D := by
  have := interval_integral_mono_of_continuous (a := 0) (b := 2 * π) (by positivity)
    ((continuous_supportFun hA).sub (continuous_supportFun hB)) ((continuous_supportFun hC).sub (continuous_supportFun hD))
    fun θ _ => h θ
  simp only [Pi.sub_apply] at this
  rw [integral_sub (intervalIntegrable2 hA _ _) (intervalIntegrable2 hB _ _), integral_sub (intervalIntegrable2 hC _ _) (intervalIntegrable2 hD _ _)] at this
  simp only [halfSupportIntegral2]
  linarith

end AuxiliaryTheory.PlanarValuation.SupportFunction
