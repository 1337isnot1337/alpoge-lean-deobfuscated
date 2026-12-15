/- Reading edition
Proves each connected component of a finite cover is a connected finite cover, and uses
preconnectedness of the discriminant complement to derive the chart derivative and
localization package.
-/

import P.GeometricBounds.C.ConstantFiberSizeAndConvexSections
import P.GeometricBounds.H.HolomorphicZeroSetsOnFiniteCovers

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace ChartLocalizationProof

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

theorem connectedComponent_isConnectedFiniteCover (hU : U.IsFiniteCover) {x : X} (hx : x ∈ U.Ω) :
    BranchedDomain.IsConnectedFiniteCover ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩ := by
  have hK := connectedComponentIn_subset U.Ω x
  refine ⟨covering_of_local_sections hU.1 (fun y hy => hU.2.1 y (hK hy)) ((continuousOn_projection hU).mono hK) fun ξ hξ => ?_,
    isConnected_connectedComponentIn_iff.2 hx⟩
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := exists_ball_sections_bijOn_fibers hU hξ
  have key : ∀ i, ∀ ζ ∈ ball ξ r, ∀ ζ' ∈ ball ξ r, σ i ζ ∈ connectedComponentIn U.Ω x →
      σ i ζ' ∈ connectedComponentIn U.Ω x := fun i ζ hζ ζ' hζ' h => by
    rw [connectedComponentIn_eq h]
    refine ((convex_ball ξ r).isPreconnected.image _ (hσ i).1.2.1).subset_connectedComponentIn
      (mem_image_of_mem _ hζ) ?_ (mem_image_of_mem _ hζ')
    rintro _ ⟨z, hz, rfl⟩
    exact ((hσ i).1.2.2 z hz).1
  have := (hU.2.2.2 ξ).to_subtype
  refine ⟨{i : U.stableLead ξ // σ i ξ ∈ connectedComponentIn U.Ω x}, inferInstance, ball ξ r, fun i => σ i, isOpen_ball,
    mem_ball_self hr, fun i => ⟨isOpen_ball, (hσ i).1.2.1, fun ζ hζ =>
      ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩⟩,
    fun i ζ hζ => (eventually_section_projection_eq hU (hσ i).1 hζ).filter_mono (nhdsWithin_mono _ hK),
    fun ζ hζ => ⟨fun i _ => ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩,
      fun i _ j _ h => Subtype.ext ((hb ζ hζ).injOn (mem_univ _) (mem_univ _) h), fun y hy => ?_⟩⟩
  obtain ⟨i, -, rfl⟩ := (hb ζ hζ).surjOn (show y ∈ U.stableLead ζ from ⟨hK hy.1, hy.2⟩)
  exact ⟨⟨i, key i ζ hζ ξ (mem_ball_self hr) hy.1⟩, mem_univ _, rfl⟩

end ChartLocalizationProof

theorem chart_localization_holds : ChartFactsFromZeroLocus := by
  intro hChart n X _ U hU
  have hc : IsPreconnected {ξ : ComplexVec n | MvPolynomial.eval ξ U.Δ ≠ 0} := by
    obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero_of_ne_zero hU.1
    simpa using (hChart n univ _ isOpen_univ isPreconnected_univ (differentiable_mv_polynomial_eval2 U.Δ).differentiableOn
      ⟨ξ, mem_univ _, hξ⟩).2.2
  have hd := fun ξ => ChartLocalizationProof.fiber_ncard_eq_degree hU hc (ξ := ξ)
  refine ⟨ChartLocalizationProof.continuousOn_projection hU, hd, fun O => ChartLocalizationProof.exists_sections_on_convex hU hd,
    fun O σ h ξ => ChartLocalizationProof.eventually_section_projection_eq hU h, ChartLocalizationProof.holomorphic_iff_exists_local_section hU,
    fun f => ChartLocalizationProof.continuousOn_of_holomorphic hU, fun hInput f hf hContra => ?_,
    fun x => ChartLocalizationProof.connectedComponent_isConnectedFiniteCover hU⟩
  have h := ChartLocalizationProof.subset_closure_holomorphic_ne_zero hChart hU hInput hf hContra
  exact ⟨h, ChartLocalizationProof.volume_image_holomorphic_zero_eq_zero hChart hU hf h⟩

end ArithmeticCore.MilnorWood2.ChartCover2
