/- Reading edition
Relates weighted L² masses on a cut-out and its ambient cover through the Jacobian,
transfers sections by multiplying or dividing by J, and concludes equal dimensions.
-/

import P.GeometricBounds.H.HolomorphicExtensionAcrossCutOut

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CutOutTransfer
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : BranchedDomain X n} {J f : X → ℂ} {φ : X → ℝ}

omit [TopologicalSpace X] in
private theorem mem_of_mem_diff_diff {A B : Set X} {x : X} (hx : x ∈ A \ (A \ B)) : x ∈ B := by
  by_contra hB
  exact hx.2 ⟨hx.1, hB⟩

private theorem continuousOn_exp_neg_weight {A : Set X} (hφ : ContinuousOn φ A) :
    ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) A :=
  ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.neg)

private theorem JacobianCutOut.weighted_mass_eq_jacobian_mass (sh : BranchedDomainBasicProperties) (h : JacobianCutOut Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : Z.IsRegularAlong f) : Z.mass2 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      Y.mass2 fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) := by
  have hc : ContinuousOn f Z.Ω := (sh n X Z h.right).2.2.2.2.2.1 f hf
  have hg : ContinuousOn (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) Z.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn hc.enorm).ennreal_mul (continuousOn_exp_neg_weight (hφ.mono h.omega_subset))
      (fun _ _ => Or.inr ENNReal.ofReal_ne_top) fun _ _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  rw [h.changeOfVariables _ hg]
  refine mass_congr fun x _ => ?_
  simp only [enorm_mul, mul_pow]
  ring

theorem JacobianCutOut.exists_lift_mul_jacobian (sh : BranchedDomainBasicProperties) (rem : L2RiemannExtension) (h : JacobianCutOut Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.bergmanSpaceWithPotential φ) : ∃ g ∈ Y.bergmanSpaceWithPotential φ, ∀ x ∈ Z.Ω, g x = f x * J x := by
  have hm : Y.mass2 (fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) < ⊤ := by
    rw [← h.weighted_mass_eq_jacobian_mass sh hφ hf.1]
    exact hf.2.2
  obtain ⟨g, hg, hg₀, he⟩ := h.exists_extension_of_weighted_mass sh rem (holomorphic_mul hf.1 h.jacobianHolomorphic) hφ hm
  refine ⟨g, ⟨hg, hg₀, lt_of_eq_of_lt (mass_congr_off_null_image h.null fun x hx => ?_) hm⟩, he⟩
  rw [he (mem_of_mem_diff_diff hx)]

theorem JacobianCutOut.mul_inv_jacobian_mem (sh : BranchedDomainBasicProperties) (h : JacobianCutOut Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Y.bergmanSpaceWithPotential φ) : f * Z.Ω.indicator J⁻¹ ∈ Z.bergmanSpaceWithPotential φ := by
  have holomorphic_restrict : Z.IsRegularAlong (f * Z.Ω.indicator J⁻¹) :=
    holomorphic_congr (holomorphic_mul (h.holomorphic_restrict hf.1) (holomorphic_inv h.jacobianHolomorphic h.jacobian_ne_zero3)) fun x hx => by
      simp [indicator_of_mem hx]
  refine ⟨holomorphic_restrict, fun x hx => by simp [indicator_of_notMem hx], ?_⟩
  rw [h.weighted_mass_eq_jacobian_mass sh hφ holomorphic_restrict]
  refine lt_of_eq_of_lt (mass_congr_off_null_image h.null fun x hx => ?_) hf.2.2
  have hxMem := mem_of_mem_diff_diff hx
  simp [indicator_of_mem hxMem, h.jacobian_ne_zero3 x hxMem]

theorem JacobianCutOut.dim_weighted_sections_eq (sh : BranchedDomainBasicProperties) (hShift29 : MeasureAndSpanFacts) (rem : L2RiemannExtension) (h : JacobianCutOut Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.bergmanSpaceWithPotential φ) = dim (Y.bergmanSpaceWithPotential φ) := by
  refine dim_image_mul_eq (Z.Ω.indicator J⁻¹) ((hShift29 n X Y h.left).2.1 _ (continuousOn_exp_neg_weight hφ)) ?_ ?_
  · refine Subset.antisymm ?_ fun f hf => ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact h.mul_inv_jacobian_mem sh hφ hg
    · obtain ⟨g, hg, he⟩ := h.exists_lift_mul_jacobian sh rem hφ hf
      refine ⟨g, hg, funext fun x => ?_⟩
      by_cases hx : x ∈ Z.Ω
      · simp [indicator_of_mem hx, he x hx, h.jacobian_ne_zero3 x hx]
      · simp [indicator_of_notMem hx, hf.2.1 x hx]
  · refine fun g hg h₀ => h.eq_zero_of_zero_on_subdomain sh hg.1 hg.2.1 fun x hx => ?_
    simpa [indicator_of_mem hx, h.jacobian_ne_zero3 x hx] using congrFun h₀ x

end ArithmeticCore.MilnorWood2.ChartCover2.CutOutTransfer
