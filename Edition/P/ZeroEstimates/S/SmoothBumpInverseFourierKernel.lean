/- Reading edition
Constructs a Schwartz kernel by inverse Fourier transformation of a smooth compactly
supported bump and proves unit integral and integrability of its absolute first moment.
-/

module

public import Mathlib

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology FourierTransform
open scoped ContDiff SchwartzMap

noncomputable def complexBump : ℝ → ℂ :=
  fun x => (((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) x : ℝ) : ℂ)

theorem complexBump_contDiff : ContDiff ℝ ∞ complexBump :=
  Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)

theorem complexBump_hasCompactSupport : HasCompactSupport complexBump :=
  (ContDiffBump.hasCompactSupport _).comp_left Complex.ofReal_zero

theorem complexBump_continuous : Continuous complexBump :=
  complexBump_contDiff.continuous

theorem complexBump_zero : complexBump 0 = 1 := by
  simp [complexBump, ContDiffBump.one_of_mem_closedBall]

noncomputable def bumpSchwartz : 𝓢(ℝ, ℂ) :=
  complexBump_hasCompactSupport.toSchwartzMap complexBump_contDiff

noncomputable def inverseBumpSchwartz : 𝓢(ℝ, ℂ) := 𝓕⁻ bumpSchwartz

noncomputable def fourierBumpSchwartz : 𝓢(ℝ, ℂ) := 𝓕 bumpSchwartz

noncomputable def inverseBumpKernel : ℝ → ℂ := 𝓕⁻ complexBump

theorem inverseBumpKernel_eq_coe : inverseBumpKernel = ⇑inverseBumpSchwartz := by
  rw [inverseBumpSchwartz, SchwartzMap.fourierInv_coe]
  rfl

theorem inverseBumpKernel_eq_integral (u : ℝ) :
    inverseBumpKernel u = ∫ ξ : ℝ, Complex.exp (2 * π * (u * ξ) * Complex.I) * complexBump ξ := by
  rw [inverseBumpKernel, Real.fourierInv_eq']
  simp [smul_eq_mul]

theorem inverseBumpKernel_integrable : Integrable inverseBumpKernel := by
  rw [inverseBumpKernel_eq_coe]
  exact inverseBumpSchwartz.integrable (μ := volume)

theorem abs_mul_norm_kernel_integrable :
    Integrable (fun u : ℝ => |u| * ‖inverseBumpKernel u‖) := by
  rw [inverseBumpKernel_eq_coe]
  simpa [Real.norm_eq_abs] using inverseBumpSchwartz.integrable_pow_mul volume 1

theorem integral_inverseBumpKernel_eq_one : ∫ u : ℝ, inverseBumpKernel u = 1 := by
  have h1 : Integrable complexBump := bumpSchwartz.integrable
  have h2 : Integrable (𝓕 complexBump) := fourierBumpSchwartz.integrable (μ := volume)
  have h3 := congrFun (complexBump_continuous.fourier_fourierInv_eq h1 h2) 0
  rw [Real.fourier_eq] at h3
  simpa [inverseBumpKernel, complexBump_zero] using h3

end ZeroEstimates
