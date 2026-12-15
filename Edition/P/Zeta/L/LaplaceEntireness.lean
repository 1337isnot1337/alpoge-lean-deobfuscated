/- Reading edition
Bounds the complex exponential on a bounded region by exp(RT) and uses it to prove the
truncated Laplace transform of a bounded measurable function is complex differentiable
everywhere.
-/

module

public import P.Zeta.T.TruncatedLaplaceCorrelation

@[expose] public section

namespace ZetaTheory.ExplicitFormula

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

open scoped Interval

theorem norm_cexp_mul_le {z : ℂ} {u T R : ℝ} (hu0 : 0 ≤ u) (hULeT2 : u ≤ T) (hz : ‖z‖ ≤ R) :
    ‖cexp (z * u)‖ ≤ Real.exp (R * T) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h1 : (z * u).re = z.re * u := by simp
  rw [h1]
  have h2 : z.re ≤ R := (Complex.re_le_norm z).trans hz
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) hu0, mul_nonneg hR (sub_nonneg.mpr hULeT2)]

theorem laplace_differentiable {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ} (hm : Measurable F) {M : ℝ}
    (hM : ∀ u ∈ Set.Icc 0 T, |F u| ≤ M) : Differentiable ℂ (truncatedLaplace T F) := by
  intro z₀
  set R : ℝ := ‖z₀‖ + 1 with hREq4
  have hComplexFMeasurable : Measurable fun u : ℝ => (F u : ℂ) := Complex.measurable_ofReal.comp hm
  have hExpMulContinuous : ∀ z : ℂ, Continuous fun u : ℝ => cexp (z * u) := fun z =>
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun u : ℝ => (F u : ℂ) * cexp (z * u))
      (volume.restrict (Ι 0 T)) := fun z =>
    (hComplexFMeasurable.mul (hExpMulContinuous z).measurable).aestronglyMeasurable
  have hMeas6 : AEStronglyMeasurable (fun u : ℝ => (F u : ℂ) * (cexp (z₀ * u) * u))
      (volume.restrict (Ι 0 T)) :=
    (hComplexFMeasurable.mul ((hExpMulContinuous z₀).mul Complex.continuous_ofReal).measurable).aestronglyMeasurable
  have hIntervalEqIoc : Ι 0 T = Set.Ioc 0 T := Set.uIoc_of_le hT
  have hBallEstimate : ∀ u ∈ Ι 0 T, ∀ z ∈ Metric.ball z₀ 1,
      ‖(F u : ℂ) * (cexp (z * u) * u)‖ ≤ M * Real.exp (R * T) * T := by
    intro u hu z hz
    rw [hIntervalEqIoc] at hu
    have hz' : ‖z‖ ≤ R := by
      have := norm_le_norm_add_norm_sub' z z₀
      rw [Metric.mem_ball, dist_eq_norm] at hz
      linarith
    have hF := hM u (Set.Ioc_subset_Icc_self hu)
    have he := norm_cexp_mul_le hu.1.le hu.2 hz'
    have hMNonneg8 : 0 ≤ M := (abs_nonneg _).trans hF
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu.1]
    calc |F u| * (‖cexp (z * u)‖ * u) ≤ M * (Real.exp (R * T) * T) := by
          exact mul_le_mul hF (mul_le_mul he hu.2 hu.1.le (Real.exp_pos _).le)
            (mul_nonneg (norm_nonneg _) hu.1.le) hMNonneg8
      _ = M * Real.exp (R * T) * T := by ring
  have hint : IntervalIntegrable (fun u : ℝ => (F u : ℂ) * cexp (z₀ * u)) volume 0 T := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => M * Real.exp (R * T))
      intervalIntegrable_const (hmeas z₀) ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun u hu => ?_)
    rw [hIntervalEqIoc] at hu
    have hF := hM u (Set.Ioc_subset_Icc_self hu)
    have he := norm_cexp_mul_le (z := z₀) (R := R) hu.1.le hu.2 (by rw [hREq4]; linarith)
    have hMNonneg8 : 0 ≤ M := (abs_nonneg _).trans hF
    change ‖(F u : ℂ) * cexp (z₀ * u)‖ ≤ M * Real.exp (R * T)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hF he (norm_nonneg _) hMNonneg8
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z u => (F u : ℂ) * cexp (z * u)) (F' := fun z u => (F u : ℂ) * (cexp (z * u) * u))
    (x₀ := z₀) (bound := fun _ => M * Real.exp (R * T) * T)
    (Metric.ball_mem_nhds z₀ one_pos) (Eventually.of_forall hmeas) hint hMeas6
    (Eventually.of_forall fun u hu z hz => hBallEstimate u hu z hz) intervalIntegrable_const
    (Eventually.of_forall fun u _ z _ => by
      have := (((hasDerivAt_id z).mul_const (u : ℂ)).cexp).const_mul (F u : ℂ)
      simpa using this)
  exact h.2.differentiableAt

end ZetaTheory.ExplicitFormula
