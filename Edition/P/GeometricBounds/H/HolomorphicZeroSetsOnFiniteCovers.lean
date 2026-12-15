/- Reading edition
Transfers holomorphic zero set results through local sections to prove density of the
nonzero locus and measure zero of the projected zero locus.
-/

import P.GeometricBounds.F.FiniteCoverLocalSectionsAndContinuity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.ChartLocalizationProof
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

private theorem eventually_mem_and_section_eq (hU : U.IsFiniteCover) {O : Set (ComplexVec n)} {σ : ComplexVec n → X}
    (h : U.IsLocalSection O σ) {ξ : ComplexVec n} (hξ : ξ ∈ O) : ∀ᶠ x in 𝓝[U.Ω] (σ ξ), U.p x ∈ O ∧ σ (U.p x) = x := by
  refine Eventually.and ?_ (eventually_section_projection_eq hU h hξ)
  exact (continuousOn_projection hU _ (h.2.2 ξ hξ).1).eventually (h.1.mem_nhds ((h.2.2 ξ hξ).2.symm ▸ hξ))

private theorem exists_ne_zero_comp_section (hU : U.IsFiniteCover) {O : Set (ComplexVec n)} {σ : ComplexVec n → X}
    (h : U.IsLocalSection O σ) {ξ : ComplexVec n} (hξ : ξ ∈ O) {f : X → ℂ} (hx : σ ξ ∈ closure {x ∈ U.Ω | f x ≠ 0}) :
    ∃ ζ ∈ O, (f ∘ σ) ζ ≠ 0 := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨y, hy, hy'⟩ := (((eventually_mem_and_section_eq hU h hξ).filter_mono
    (nhdsWithin_mono _ (sep_subset _ fun x => f x ≠ 0))).and self_mem_nhdsWithin).exists
  exact ⟨U.p y, hy.1, by rw [Function.comp_apply, hy.2]; exact hy'.2⟩

theorem subset_closure_holomorphic_ne_zero (hClosedLocus : HolomorphicZeroSetProperties) (hU : U.IsFiniteCover) (hc : IsPreconnected U.Ω) {f : X → ℂ} (hf : U.IsRegularAlong f)
    (hNonzero : ∃ x ∈ U.Ω, f x ≠ 0) : U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0} := by
  have := isPreconnected_iff_preconnectedSpace.1 hc
  obtain ⟨x₀, hx₀⟩ := hNonzero
  have hopen : IsOpen (Subtype.val ⁻¹' closure {x ∈ U.Ω | f x ≠ 0} : Set U.Ω) := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨r, hr, σ, -, hσ, -⟩ := exists_ball_sections_bijOn_fibers hU (hU.2.1 x x.2)
    obtain ⟨hs, e⟩ := hσ ⟨x, x.2, rfl⟩
    have hm := mem_ball_self (x := U.p x) hr
    have hd := (hClosedLocus n _ _ isOpen_ball (convex_ball _ _).isPreconnected (hf _ _ hs)
      (exists_ne_zero_comp_section hU hs hm (by rw [e]; exact hx))).1
    have hTendsto := eventually_mem_and_section_eq hU hs hm
    rw [e, nhdsWithin_eq_map_subtype_coe x.2] at hTendsto
    filter_upwards [mem_map.1 hTendsto] with y hy
    have h := ((hs.2.1 _ hy.1).mono (sep_subset _ _)).mem_closure (hd hy.1)
      (t := {x ∈ U.Ω | f x ≠ 0}) fun ζ hζ => ⟨(hs.2.2 ζ hζ.1).1, hζ.2⟩
    rwa [hy.2] at h
  have h := IsClopen.eq_univ ⟨isClosed_closure.preimage continuous_subtype_val, hopen⟩
    ⟨⟨x₀, hx₀.1⟩, subset_closure hx₀⟩
  exact fun x hx => h.ge (mem_univ (⟨x, hx⟩ : U.Ω))

theorem volume_image_holomorphic_zero_eq_zero (hClosedLocus : HolomorphicZeroSetProperties) (hU : U.IsFiniteCover) {f : X → ℂ} (hf : U.IsRegularAlong f)
    (hd : U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0}) : volume (U.p '' {x ∈ U.Ω | f x = 0}) = 0 := by
  refine measure_null_of_locally_null _ ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := exists_ball_sections_bijOn_fibers hU (hU.2.1 x hx.1)
  have := (hU.2.2.2 (U.p x)).to_subtype
  have hm := mem_ball_self (x := U.p x) hr
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds _ hr), measure_mono_null
    (t := ⋃ i, {ζ ∈ ball (U.p x) r | (f ∘ σ i) ζ = 0}) ?_ (measure_iUnion_null fun i => ?_)⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hyb⟩
    obtain ⟨i, -, hi⟩ := (hb _ hyb).surjOn (show y ∈ U.stableLead (U.p y) from ⟨hy.1, rfl⟩)
    exact mem_iUnion.2 ⟨i, hyb, (congrArg f hi).trans hy.2⟩
  · exact (hClosedLocus n _ _ isOpen_ball (convex_ball _ _).isPreconnected (hf _ _ (hσ i).1)
      (exists_ne_zero_comp_section hU (hσ i).1 hm (hd ((hσ i).1.2.2 _ hm).1))).2.1

end ArithmeticCore.MilnorWood2.ChartCover2.ChartLocalizationProof
