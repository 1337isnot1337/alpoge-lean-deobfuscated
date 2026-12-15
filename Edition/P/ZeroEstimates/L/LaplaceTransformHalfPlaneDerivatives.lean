/- Reading edition
Defines the complex Laplace transform and proves differentiability on a right half-plane
with iterated derivatives obtained by multiplying the integrand by powers of −t.
-/

module

public import Mathlib

@[expose] public section

namespace ZeroEstimates.LaplaceTheory

open Real MeasureTheory Filter Topology Set

noncomputable def laplaceTransform (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), g t * Complex.exp (-s * t)

theorem aestronglyMeasurable_of_laplace {g : ℝ → ℂ} {σ : ℝ}
    (h : IntegrableOn (fun t : ℝ => g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0)) :
    AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
  have hc : Continuous (fun t : ℝ => Complex.exp ((σ : ℂ) * t)) := by fun_prop
  refine (h.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr (ae_of_all _ fun t => ?_)
  simp only [Pi.mul_apply, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
    mul_one]

theorem norm_laplace_integrand_eq_re (g : ℝ → ℂ) (s : ℂ) (t : ℝ) :
    ‖g t * Complex.exp (-s * t)‖ = ‖g t * Complex.exp (-(s.re : ℂ) * t)‖ := by
  simp [Complex.norm_exp]

theorem integrableOn_laplace_of_re {g : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0))
    {s : ℂ} (hs : σ₀ < s.re) :
    IntegrableOn (fun t : ℝ => g t * Complex.exp (-s * t)) (Ioi 0) := by
  have hm := aestronglyMeasurable_of_laplace (hint s.re hs)
  have hc : Continuous (fun t : ℝ => Complex.exp (-s * t)) := by fun_prop
  exact Integrable.mono (hint s.re hs) (hm.mul hc.aestronglyMeasurable)
    (ae_of_all _ fun t => (norm_laplace_integrand_eq_re g s t).le)

theorem mul_exp_neg_le {δ t : ℝ} (hδ : 0 < δ) : t * rexp (-δ * t) ≤ 1 / δ := by
  have h := Real.add_one_le_exp (δ * t)
  have e : rexp (-δ * t) * rexp (δ * t) = 1 := by rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (-δ * t)
  rw [le_div_iff₀ hδ]
  nlinarith [mul_nonneg hE.le (sub_nonneg.2 h)]

theorem integrableOn_laplace_neg_mul {g : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0)) :
    ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => (-(t : ℂ) * g t) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
  intro σ hσ
  have hσ' : σ₀ < (σ₀ + σ) / 2 := by linarith
  have hδ : 0 < σ - (σ₀ + σ) / 2 := by linarith
  have hc : Continuous (fun t : ℝ =>
      -(t : ℂ) * Complex.exp (-((σ - (σ₀ + σ) / 2 : ℝ) : ℂ) * t)) := by fun_prop
  have hb : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖-(t : ℂ) * Complex.exp (-((σ - (σ₀ + σ) / 2 : ℝ) : ℂ) * t)‖ ≤
        1 / (σ - (σ₀ + σ) / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) ≤ t := le_of_lt (show (0 : ℝ) < t from ht)
    have hn : ‖-(t : ℂ) * Complex.exp (-((σ - (σ₀ + σ) / 2 : ℝ) : ℂ) * t)‖ =
        t * rexp (-(σ - (σ₀ + σ) / 2) * t) := by
      rw [norm_mul, norm_neg, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg ht']
      congr 2
      simp
    rw [hn]
    exact mul_exp_neg_le hδ
  refine ((hint _ hσ').bdd_mul hc.aestronglyMeasurable hb).congr (ae_of_all _ fun t => ?_)
  have he : Complex.exp (-(σ : ℂ) * t) = Complex.exp (-((σ - (σ₀ + σ) / 2 : ℝ) : ℂ) * t) *
      Complex.exp (-(((σ₀ + σ) / 2 : ℝ) : ℂ) * t) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only
  rw [he]
  ring

theorem hasDerivAt_laplace_transform {g : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0))
    {s : ℂ} (hs : σ₀ < s.re) :
    HasDerivAt (laplaceTransform g) (laplaceTransform (fun t => -(t : ℂ) * g t) s) s := by
  have hε0 : 0 < (s.re - σ₀) / 2 := by linarith
  have hσ : σ₀ < s.re - (s.re - σ₀) / 2 := by linarith
  have hm := aestronglyMeasurable_of_laplace (hint (σ₀ + 1) (by linarith))
  have hneg : Continuous (fun t : ℝ => -(t : ℂ)) := by fun_prop
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (z : ℂ) (t : ℝ) => g t * Complex.exp (-z * t))
    (F' := fun (z : ℂ) (t : ℝ) => (-(t : ℂ) * g t) * Complex.exp (-z * t))
    (bound := fun (t : ℝ) => ‖(-(t : ℂ) * g t) *
      Complex.exp (-((s.re - (s.re - σ₀) / 2 : ℝ) : ℂ) * t)‖)
    (Metric.ball_mem_nhds s hε0)
    (Eventually.of_forall fun z => hm.mul (by fun_prop : Continuous
      (fun t : ℝ => Complex.exp (-z * t))).aestronglyMeasurable)
    (integrableOn_laplace_of_re hint hs)
    ((hneg.aestronglyMeasurable.mul hm).mul
      (by fun_prop : Continuous (fun t : ℝ => Complex.exp (-s * t))).aestronglyMeasurable)
    ?_ (integrableOn_laplace_neg_mul hint _ hσ).norm ?_
  · exact key.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht' : (0 : ℝ) < t := ht
    have hReLower : s.re - (s.re - σ₀) / 2 < z.re := by
      have h1 : dist z s < (s.re - σ₀) / 2 := hz
      rw [Complex.dist_eq] at h1
      have h2 := Complex.abs_re_le_norm (z - s)
      rw [Complex.sub_re] at h2
      have h3 := neg_abs_le (z.re - s.re)
      linarith
    rw [norm_mul, norm_mul (-(t : ℂ) * g t), Complex.norm_exp, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith [mul_lt_mul_of_pos_right hReLower ht']
  · filter_upwards with t z _
    have h := (((hasDerivAt_neg z).mul_const (t : ℂ)).cexp).const_mul (g t)
    convert h using 1
    ring

theorem differentiableOn_laplace_transform {g : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0)) :
    DifferentiableOn ℂ (laplaceTransform g) {s : ℂ | σ₀ < s.re} :=
  fun _ hs => (hasDerivAt_laplace_transform hint hs).differentiableAt.differentiableWithinAt

theorem isOpen_right_half_plane2 (σ₀ : ℝ) : IsOpen {s : ℂ | σ₀ < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem iteratedDeriv_laplace_transform (n : ℕ) : ∀ {g : ℝ → ℂ} {σ₀ : ℝ},
    (∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(σ : ℂ) * t)) (Ioi 0)) →
    ∀ {s : ℂ}, σ₀ < s.re →
      iteratedDeriv n (laplaceTransform g) s = laplaceTransform (fun t => (-(t : ℂ)) ^ n * g t) s := by
  induction n with
  | zero => intro g σ₀ _ s _; simp
  | succ n ih =>
    intro g σ₀ hg s hs
    rw [iteratedDeriv_succ']
    have heq : deriv (laplaceTransform g) =ᶠ[𝓝 s] laplaceTransform (fun t => -(t : ℂ) * g t) := by
      filter_upwards [(isOpen_right_half_plane2 σ₀).mem_nhds hs] with z hz
      exact (hasDerivAt_laplace_transform hg hz).deriv
    rw [heq.iteratedDeriv_eq n, ih (integrableOn_laplace_neg_mul hg) hs]
    congr 1
    funext t
    ring

end ZeroEstimates.LaplaceTheory
