/- Reading edition
Shows almost every affine slice has nonzero discriminant, and that such slices remain
finite covers with the same degree as the original cover.
-/

import P.GeometricBounds.F.FiberSumsAndLocalSectionUniqueness
import P.GeometricBounds.L.LocalTrivializationsOfCoverings
import P.GeometricBounds.A.AffineGraphSlicesOfFiniteCovers

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace SliceProperties

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X (n + 1)} {a : ComplexVec (n + 1)}

theorem ae_slice_discriminant_ne_zero (hPreconnected3 : HolomorphicZeroSetProperties) (hU : U.IsFiniteCover) : ∀ᵐ a : ComplexVec (n + 1), (U.slice a).Δ ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero_of_ne_zero hU.1
  have hd : Differentiable ℂ fun a : ComplexVec (n + 1) => MvPolynomial.eval (affineGraph2 a (Fin.tail ξ)) U.Δ :=
    (differentiable_mv_polynomial_eval2 U.Δ).comp (differentiable_affine_graph_parameter _)
  have h0 := (hPreconnected3 (n + 1) univ _ isOpen_univ isPreconnected_univ hd.differentiableOn
    ⟨Pi.single 0 (ξ 0), mem_univ _, by rwa [affine_graph_single_tail]⟩).2.1
  refine measure_mono_null (fun a ha => ?_) h0
  have ha' : (U.slice a).Δ = 0 := not_not.1 ha
  refine ⟨mem_univ _, ?_⟩
  rw [← eval_slice_delta, ha', map_zero]

theorem slice_isFiniteCover (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).IsFiniteCover := by
  obtain ⟨hp, -, -, hloc, -⟩ := sh _ X U hU
  have hsub : (U.slice a).Ω ⊆ U.Ω := fun x hx => hx.1
  have hg : Continuous (affineGraph2 a) := (differentiable_affine_graph a).continuous
  refine covering_of_local_sections ha (fun x hx => ?_) ?_ fun z hz => ?_
  · rw [eval_slice_delta, ((mem_slice_domain_iff U a x).1 hx).2]
    exact hU.2.1 x hx.1
  · exact continuousOn_pi.2 fun i => (continuousOn_pi.1 hp i.succ).mono hsub
  · rw [eval_slice_delta] at hz
    obtain ⟨r, hr, σ, -, hσ, hb⟩ := exists_ball_sections_bij_on_fibers sh hU hz
    refine ⟨Fin U.indexWeight, inferInstance, affineGraph2 a ⁻¹' ball (affineGraph2 a z) r, fun i => σ i ∘ affineGraph2 a,
      isOpen_ball.preimage hg, mem_ball_self hr, fun i => local_section_comp_affine_graph U a (hσ i), fun i ζ hζ => ?_,
      fun ζ hζ => ?_⟩
    · filter_upwards [nhdsWithin_mono _ hsub (hloc _ _ (hσ i) _ hζ), self_mem_nhdsWithin] with x hx hx'
      rw [Function.comp_apply, ((mem_slice_domain_iff U a x).1 hx').2, hx]
    · rw [slice_fiber_eq]
      exact hb _ hζ

theorem slice_indexWeight_eq (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).indexWeight = U.indexWeight := by
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_of_ne_zero ha
  rw [← (sh _ X _ (slice_isFiniteCover sh hU ha)).2.1 z hz, slice_fiber_eq]
  exact (sh _ X U hU).2.1 _ (by rwa [eval_slice_delta] at hz)

end SliceProperties

end ArithmeticCore.MilnorWood2.ChartCover2
