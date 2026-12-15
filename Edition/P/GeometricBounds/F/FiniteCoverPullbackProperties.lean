/- Reading edition
Proves that fiber sums preserve holomorphicity under finite cover pullbacks, relates
pulled-back integrals to fiberwise infinite sums, composes pullback degrees
multiplicatively, and assembles the bundled pullback cover properties.
-/

import P.GeometricBounds.F.FiniteCoverPullbacksAndDegree

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace CoverPullback

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : BranchedDomain X n} {π : X' → X}

theorem holomorphic_fiber_sum_pull (hπ : U.IsCoveringOfDegree π d) {f : X' → ℂ} (hf : (U.pull π).IsRegularAlong f) :
    U.IsRegularAlong fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z := by
  intro O σ hσ ξ hξ
  have hx := (hσ.2.2 ξ hξ).1
  obtain ⟨W, τ, hW, hτ, -⟩ := exists_local_sheets_of_coveringOn hπ.1 hx
  have : Fintype (π ⁻¹' {σ ξ}) := (finite_of_encard_eq_coe (hπ.2 _ hx)).fintype
  have hOpenInter : IsOpen (O ∩ σ ⁻¹' W) := hσ.2.1.isOpen_inter_preimage hσ.1 hτ.isOpen
  have hPullProp : ∀ z, (U.pull π).IsLocalSection (O ∩ σ ⁻¹' W) (τ z ∘ σ) := fun z =>
    ⟨hOpenInter, (hτ.continuousOn z).comp (hσ.2.1.mono inter_subset_left) fun ζ hζ => hζ.2, fun ζ hζ => by
      have e : π (τ z (σ ζ)) = σ ζ := hτ.proj_section z hζ.2
      exact ⟨show π (τ z (σ ζ)) ∈ U.Ω from e.symm ▸ (hσ.2.2 ζ hζ.1).1,
        show U.p (π (τ z (σ ζ))) = ζ from e.symm ▸ (hσ.2.2 ζ hζ.1).2⟩⟩
  have hd : DifferentiableOn ℂ (fun ζ => ∑ z, f (τ z (σ ζ))) (O ∩ σ ⁻¹' W) :=
    DifferentiableOn.fun_sum fun z _ => hf _ _ (hPullProp z)
  have hd' : DifferentiableOn ℂ ((fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∘ σ) (O ∩ σ ⁻¹' W) :=
    hd.congr fun ζ hζ => finsum_mem_eq_sum_of_bijOn (hτ.bijOn _ hζ.2) f
  exact (hd'.differentiableAt (hOpenInter.mem_nhds ⟨hξ, hW⟩)).differentiableWithinAt

omit [TopologicalSpace X] [TopologicalSpace X'] in
theorem mass_pull_eq_mass_tsum_fiber (g : X' → ℝ≥0∞) : (U.pull π).mass2 g = U.mass2 fun x => ∑' z : π ⁻¹' {x}, g z := by
  refine lintegral_congr fun ξ => ?_
  rw [show (U.pull π).stableLead ξ = ⋃ x ∈ U.stableLead ξ, π ⁻¹' {x} from
    (biUnion_preimage_singleton π (U.stableLead ξ)).symm]
  exact ENNReal.tsum_biUnion' (pairwiseDisjoint_fiber π _)

theorem pullback_cover_comp (hπ : U.IsCoveringOfDegree π d) {X'' : Type} [TopologicalSpace X''] {ϖ : X'' → X'} {e : ℕ}
    (hϖ : (U.pull π).IsCoveringOfDegree ϖ e) : U.IsCoveringOfDegree (π ∘ ϖ) (e * d) := by
  have hf : ∀ x ∈ U.Ω, (π ⁻¹' {x}).Finite := fun x hx => finite_of_encard_eq_coe (hπ.2 x hx)
  refine ⟨covering_map_on_comp_of_finite_fibers hπ.1 hf hϖ.1, fun x hx => ?_⟩
  rw [preimage_comp, encard_preimage_of_const_fiber (hf x hx) (d := e) fun z hz => hϖ.2 z (show π z ∈ U.Ω from hz.symm ▸ hx),
    hπ.2 x hx, Nat.cast_mul]

end CoverPullback

theorem pullback_cover_properties : ChartDerivativeImpliesCompatibility := by
  intro sh n X X' _ _ U π d hU hπ
  exact ⟨CoverPullback.isFiniteCover_pull hU hπ, CoverPullback.degree_pull sh hU hπ, fun _ => CoverPullback.holomorphic_pull hπ,
    fun _ => CoverPullback.regular_pull hπ, fun _ => CoverPullback.log_weight_pull hπ,
    fun _ => CoverPullback.log_weight_span_pull hπ, fun _ => CoverPullback.holomorphic_fiber_sum_pull hπ, CoverPullback.mass_pull_eq_mass_tsum_fiber,
    fun _ _ hd => CoverPullback.coordinate_change_pull hπ hd, fun _ _ _ _ => CoverPullback.pullback_cover_comp hπ⟩

end ArithmeticCore.MilnorWood2.ChartCover2
