/- Reading edition
Combines extension of weighted bounded sections across a Jacobian cut-out with restriction
to show the section spaces on both covers have equal dimension.
-/

import P.GeometricBounds.H.HolomorphicExtensionAcrossCutOut

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CutOutTransfer
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : BranchedDomain X n} {J f : X → ℂ} {φ : X → ℝ}

theorem JacobianCutOut.exists_bounded_step_extension (sh : BranchedDomainBasicProperties) (rem : L2RiemannExtension) (h : JacobianCutOut Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.boundedStepPoints φ) : ∃ g ∈ Y.boundedStepPoints φ, EqOn g f Z.Ω := by
  obtain ⟨hf₁, -, C, hC⟩ := hf
  obtain ⟨G, hG, hG₀, hGf⟩ := h.exists_extension_of_pointwise_bound sh rem hf₁ hφ hC
  refine ⟨G, ⟨hG, hG₀, C, fun x hx => ?_⟩, hGf⟩
  have c₁ : ContinuousOn (fun y => ‖G y‖ ^ 2) Y.Ω := ((sh n X Y h.left).2.2.2.2.2.1 G hG).norm.pow 2
  have c₂ : ContinuousOn (fun y => C * Real.exp (φ y)) Y.Ω := continuousOn_const.mul hφ.rexp
  exact ContinuousWithinAt.closure_le (h.dense hx) ((c₁ x hx).mono h.omega_subset) ((c₂ x hx).mono h.omega_subset)
    fun y hy => by rw [hGf hy]; exact hC y hy

theorem JacobianCutOut.dim_bounded_sections_eq (sh : BranchedDomainBasicProperties) (hJacobianStep : MeasureAndSpanFacts) (rem : L2RiemannExtension) (h : JacobianCutOut Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.boundedStepPoints φ) = dim (Y.boundedStepPoints φ) := by
  have on : ∀ g : X → ℂ, EqOn g (g * Z.Ω.indicator 1) Z.Ω := fun g x hx => by simp [hx]
  have off : ∀ g : X → ℂ, ∀ x ∉ Z.Ω, (g * Z.Ω.indicator 1 : X → ℂ) x = 0 := fun g x hx => by simp [hx]
  refine dim_image_mul_eq (Z.Ω.indicator 1) ((hJacobianStep n X Y h.left).2.2.1 φ) (Subset.antisymm ?_ fun f hf => ?_) ?_
  · rintro _ ⟨g, ⟨hg, -, C, hC⟩, rfl⟩
    exact ⟨holomorphic_congr (h.holomorphic_restrict hg) (on g), off g, C, fun x hx => by simpa [hx] using hC x (h.omega_subset hx)⟩
  · obtain ⟨g, hg, e⟩ := h.exists_bounded_step_extension sh rem hφ hf
    refine ⟨g, hg, funext fun x => ?_⟩
    by_cases hx : x ∈ Z.Ω
    · exact (on g hx).symm.trans (e hx)
    · exact (off g x hx).trans (hf.2.1 x hx).symm
  · exact fun g hg e => h.eq_zero_of_zero_on_subdomain sh hg.1 hg.2.1 fun x hx => (on g hx).trans (congrFun e x)

end ArithmeticCore.MilnorWood2.ChartCover2.CutOutTransfer
