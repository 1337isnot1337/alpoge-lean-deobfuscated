/- Reading edition
Constructs local sections enumerating nearby fibers, characterizes holomorphicity using
sections through each point, and deduces continuity on the covering domain.
-/

import P.GeometricBounds.H.HolomorphicRegularClosureLemmas
import P.GeometricBounds.L.LocalTrivializationsOfCoverings

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.ChartLocalizationProof
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

theorem continuousOn_projection (hU : U.IsFiniteCover) : ContinuousOn U.p U.Ω := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  exact fun x => hU.2.2.1.continuousAt (hU.2.1 x x.2)

private theorem exists_eventually_left_inverse_proj (hU : U.IsFiniteCover) {x : X} (hx : x ∈ U.Ω) :
    ∃ τ : ComplexVec n → X, ∀ᶠ y in 𝓝[U.Ω] x, τ (U.p y) = y := by
  obtain ⟨O, τ, hO, hτ, e⟩ := exists_local_sheets_of_coveringOn hU.2.2.1 (hU.2.1 x hx)
  have h := hτ.eventually_section_proj_eq ⟨⟨x, hx⟩, rfl⟩ hO
  rw [e] at h
  refine ⟨fun ζ => τ ⟨⟨x, hx⟩, rfl⟩ ζ, ?_⟩
  rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  exact h.mono fun y hy => congrArg Subtype.val hy.2

theorem eventually_section_projection_eq (hU : U.IsFiniteCover) {O : Set (ComplexVec n)} {σ : ComplexVec n → X} (h : U.IsLocalSection O σ)
    {ξ : ComplexVec n} (hξ : ξ ∈ O) : ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x := by
  obtain ⟨hx, hp⟩ := h.2.2 ξ hξ
  obtain ⟨τ, hτ⟩ := exists_eventually_left_inverse_proj hU hx
  have h1 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
    simpa only [ContinuousWithinAt, hp] using continuousOn_projection hU _ hx
  have h2 := (tendsto_section_nhds_within h hξ).comp h1
  filter_upwards [hτ, h2.eventually hτ, h1.eventually (h.1.mem_nhds hξ)] with x e e' hO
  rw [Function.comp_apply, (h.2.2 _ hO).2] at e'
  exact e'.symm.trans e

theorem exists_ball_sections_bijOn_fibers (hU : U.IsFiniteCover) {ξ : ComplexVec n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ σ : U.stableLead ξ → ComplexVec n → X, (∀ ζ ∈ ball ξ r, MvPolynomial.eval ζ U.Δ ≠ 0) ∧
      (∀ i, U.IsLocalSection (ball ξ r) (σ i) ∧ σ i ξ = i) ∧
        ∀ ζ ∈ ball ξ r, BijOn (fun i => σ i ζ) univ (U.stableLead ζ) := by
  obtain ⟨O, τ, hMem2, hτ, e⟩ := exists_local_sheets_of_coveringOn hU.2.2.1 hξ
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hτ.isOpen.inter (isOpen_polynomial_nonzero U.Δ)) ξ ⟨hMem2, hξ⟩
  let j : U.stableLead ξ → U.Ω.domRestrict U.p ⁻¹' {ξ} := fun x => ⟨⟨x, x.2.1⟩, x.2.2⟩
  have hs : ∀ i, U.IsLocalSection (ball ξ r) fun ζ => τ (j i) ζ := fun i =>
    ⟨isOpen_ball, continuous_subtype_val.comp_continuousOn ((hτ.continuousOn _).mono fun _ hζ => (hb hζ).1),
      fun ζ hζ => ⟨(τ (j i) ζ).2, hτ.proj_section _ (hb hζ).1⟩⟩
  refine ⟨r, hr, fun i ζ => τ (j i) ζ, fun ζ hζ => (hb hζ).2, fun i => ⟨hs i, congrArg Subtype.val (e (j i))⟩,
    fun ζ hζ => ⟨fun i _ => (hs i).2.2 ζ hζ, fun i _ i' _ hi => ?_, fun x hx => ?_⟩⟩
  · have := (hτ.bijOn ζ (hb hζ).1).injOn (mem_univ (j i)) (mem_univ (j i')) (Subtype.ext hi)
    exact Subtype.ext (congrArg (fun y => y.1.1) this)
  · obtain ⟨i, -, hi⟩ := (hτ.bijOn ζ (hb hζ).1).surjOn (show (⟨x, hx.1⟩ : U.Ω) ∈ _ from hx.2)
    exact ⟨⟨i.1.1, i.1.2, i.2⟩, mem_univ _, congrArg Subtype.val hi⟩

theorem holomorphic_iff_exists_local_section (hU : U.IsFiniteCover) (f : X → ℂ) : U.IsRegularAlong f ↔ ∀ x ∈ U.Ω, ∃ O σ, U.IsLocalSection O σ ∧ U.p x ∈ O ∧
    σ (U.p x) = x ∧ DifferentiableOn ℂ (f ∘ σ) O := by
  constructor
  · intro hf x hx
    obtain ⟨r, hr, σ, -, hσ, -⟩ := exists_ball_sections_bijOn_fibers hU (hU.2.1 x hx)
    obtain ⟨hs, e⟩ := hσ ⟨x, hx, rfl⟩
    exact ⟨_, _, hs, mem_ball_self hr, e, hf _ _ hs⟩
  · intro H O σ h ξ hξ
    obtain ⟨hx, hp⟩ := h.2.2 ξ hξ
    obtain ⟨O', σ', h', hMem, e, hd⟩ := H _ hx
    rw [hp] at hMem e
    have h1 := eventually_section_projection_eq hU h' hMem
    rw [e] at h1
    refine ((hd.differentiableAt (h'.1.mem_nhds hMem)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(tendsto_section_nhds_within h hξ).eventually h1, h.1.mem_nhds hξ] with ζ hζ hO
    rw [(h.2.2 ζ hO).2] at hζ
    simp only [Function.comp_apply, hζ]

theorem continuousOn_of_holomorphic (hU : U.IsFiniteCover) {f : X → ℂ} (hf : U.IsRegularAlong f) : ContinuousOn f U.Ω := by
  intro x hx
  obtain ⟨O, σ, h, hO, e, hd⟩ := (holomorphic_iff_exists_local_section hU f).1 hf x hx
  have h1 := eventually_section_projection_eq hU h hO
  rw [e] at h1
  have h2 := (hd.continuousOn.continuousAt (h.1.mem_nhds hO)).comp_continuousWithinAt (continuousOn_projection hU x hx)
  refine h2.congr_of_eventuallyEq (h1.mono fun y hy => ?_) ?_
  · simp only [Function.comp_apply, hy]
  · simp only [Function.comp_apply, e]

end ArithmeticCore.MilnorWood2.ChartCover2.ChartLocalizationProof
