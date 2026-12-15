/- Reading edition
Uses the squared norm of the complex Jacobian determinant to derive change of variables
and transfer mass for functions supported on a single injective chart.
-/

import P.GeometricBounds.L.LocalInversesAndCutOutDomains
import P.GeometricBounds.M.MassAsIntegralOverSections

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.DisjointCoverMeasure
open Hyperbolic2 (ComplexVec normSq2)

variable {n : ℕ}

theorem of_real_abs_det_restrict_scalars (A : ComplexVec n →L[ℂ] ComplexVec n) :
    ENNReal.ofReal |(A.restrictScalars ℝ).det| = ‖A.det‖ₑ ^ 2 := by
  have h : (A.restrictScalars ℝ).det = ‖A.det‖ ^ 2 := by
    have h₁ := LinearMap.det_restrictScalars (R := ℝ) (f := (A : ComplexVec n →ₗ[ℂ] ComplexVec n))
    rw [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq] at h₁
    exact h₁
  rw [h, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem lintegral_image_complex_injOn {T : ComplexVec n → ComplexVec n} {O : Set (ComplexVec n)} (hO : IsOpen O) (hT : DifferentiableOn ℂ T O)
    (hi : InjOn T O) (G : ComplexVec n → ℝ≥0∞) :
    MeasurableSet (T '' O) ∧ ∫⁻ η in T '' O, G η = ∫⁻ ξ in O, ‖(fderiv ℂ T ξ).det‖ₑ ^ 2 * G (T ξ) := by
  have hd : ∀ ξ ∈ O, HasFDerivWithinAt T ((fderiv ℂ T ξ).restrictScalars ℝ) O ξ := fun ξ hξ =>
    ((hT.differentiableAt (hO.mem_nhds hξ)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  refine ⟨measurable_image_of_fderivWithin hO.measurableSet hd hi, ?_⟩
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hO.measurableSet hd hi]
  simp only [of_real_abs_det_restrict_scalars]

theorem mass_change_of_variables_on_section {X : Type} [TopologicalSpace X] {U V : BranchedDomain X n} {J : X → ℂ} (h : U.IsLeadingScaledAuto V J)
    {O : Set (ComplexVec n)} {σ : ComplexVec n → X} (hσ : U.IsLocalSection O σ) (hV : MapsTo σ O V.Ω) (hi : InjOn (V.p ∘ σ) O)
    {G : X → ℝ≥0∞} (hG : ∀ x ∉ σ '' O, G x = 0) : V.mass2 G = U.mass2 fun x => ‖J x‖ₑ ^ 2 * G x := by
  have hc : (withDomain U V).IsLocalSection O σ := ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hV hξ, (hσ.2.2 ξ hξ).2⟩⟩
  have hT : DifferentiableOn ℂ (V.p ∘ σ) O := differentiableOn_pi.2 fun i => holomorphic_auto_coord h i O σ hc
  obtain ⟨hm, he⟩ := lintegral_image_complex_injOn hσ.1 hT hi fun η => G (σ (Function.invFunOn (V.p ∘ σ) O η))
  have hinv := hi.leftInvOn_invFunOn
  rw [mass_eq_lintegral_section (U := V) (σ := fun η => σ (Function.invFunOn (V.p ∘ σ) O η)) hm, he,
    mass_eq_lintegral_section hσ.1.measurableSet hσ.2.2]
  · refine setLIntegral_congr_fun hσ.1.measurableSet fun ξ hξ => ?_
    rw [hinv hξ, h.2.2.2.2.2.2 O σ hσ ξ hξ (hV hξ)]
  · intro x _ hx
    rw [hG x hx, mul_zero]
  · rintro _ ⟨ξ, hξ, rfl⟩
    rw [hinv hξ]
    exact ⟨hV hξ, rfl⟩
  · intro x _ hx
    refine hG x ?_
    rintro ⟨ξ, hξ, rfl⟩
    exact hx ⟨_, ⟨ξ, hξ, rfl⟩, by simp only; rw [hinv hξ]⟩

end ArithmeticCore.MilnorWood2.ChartCover2.DisjointCoverMeasure
