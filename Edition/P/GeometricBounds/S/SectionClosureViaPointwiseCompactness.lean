/- Reading edition
Uses compactness of pointwise bounded functions vanishing outside a domain and
preservation of holomorphicity under restriction by indicators to establish section
closure.
-/

import P.GeometricBounds.C.CanonicalWeightFromLocalEstimates

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

variable {X : Type} {n : ℕ}

private theorem holomorphic_indicator_domain [TopologicalSpace X] {U : BranchedDomain X n} {f : X → ℂ} (hf : U.IsRegularAlong f) : U.IsRegularAlong (U.Ω.indicator f) := by
  intro O σ hσ
  refine (hf O σ hσ).congr fun ξ hξ => ?_
  simp [Function.comp, Set.indicator_of_mem (hσ.2.2 ξ hξ).1]

private theorem isCompact_supported_norm_sq_bound (Ω : Set X) (w : X → ℝ) :
    IsCompact {f : X → ℂ | ∀ x, (x ∈ Ω → ‖f x‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → f x = 0)} := by
  have hpi : {f : X → ℂ | ∀ x, (x ∈ Ω → ‖f x‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → f x = 0)} =
      Set.pi univ fun x => {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} := by
    ext f; simp
  rw [hpi]
  refine isCompact_univ_pi fun x => ?_
  by_cases hx : x ∈ Ω
  · have hSetEq18 : {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} = {z : ℂ | ‖z‖ ^ 2 ≤ w x} := by
      ext z; simp [hx]
    rw [hSetEq18]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := √(w x))).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff, ← abs_norm]
    exact Real.abs_le_sqrt hz
  · have hSetEq18 : {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} = {0} := by
      ext z; simp [hx]
    rw [hSetEq18]
    exact isCompact_singleton

theorem section_closure_reduction : SectionClosureReduction := by
  classical
  intro hAddLaws n X _ U φ G A C hU hφ hG hA hBounded x₀ hx₀
  obtain ⟨hxMem, hxZeroSpec2⟩ := hx₀
  set W := Submodule.span ℂ (U.boundedStepPoints φ)
  have hSpanEq : (W : Set (X → ℂ)) = U.boundedStepPoints φ := (hAddLaws.mass n X U hU).2.2.1 φ
  have : FiniteDimensional ℂ W := ((hAddLaws.chartAux n X U hU).2 φ hφ).2.1
  have hcont : ∀ f, U.IsRegularAlong f → ContinuousOn f U.Ω := (hAddLaws.hAddition3 n X U hU).2.2.2.2.2.1
  choose! f hfhol hOnSet hfG using hBounded
  set F : X → X → ℂ := fun x => U.Ω.indicator (f x)
  have hFMem : ∀ x ∈ A, F x ∈ W := fun x hx => Submodule.subset_span
    ⟨holomorphic_indicator_domain (hfhol x hx), fun y hy => Set.indicator_of_notMem hy _,
      C, fun y hy => by simp only [F, Set.indicator_of_mem hy]; exact hOnSet x hx y hy⟩
  have : (𝓝[A] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxZeroSpec2
  set u := Ultrafilter.of (𝓝[A] x₀)
  have hu : (u : Filter X) ≤ 𝓝[A] x₀ := Ultrafilter.of_le _
  have hEventuallyA : ∀ᶠ x in (u : Filter X), x ∈ A := hu self_mem_nhdsWithin
  have hLeNhds : (u : Filter X) ≤ 𝓝[U.Ω] x₀ := hu.trans (nhdsWithin_mono _ hA)
  obtain ⟨g, hgMem, hg⟩ := (isCompact_supported_norm_sq_bound U.Ω fun y => C * Real.exp (φ y)).ultrafilter_le_nhds
    (u.map F) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact hEventuallyA.mono fun x hx y => ⟨fun hy => by simp only [F, Set.indicator_of_mem hy]; exact hOnSet x hx y hy,
        fun hy => Set.indicator_of_notMem hy _⟩)
  have hFg : Tendsto F u (𝓝 g) := by rwa [Ultrafilter.coe_map] at hg
  have hgMemW : g ∈ W := (Submodule.closed_of_finiteDimensional W).mem_of_tendsto hFg (hEventuallyA.mono hFMem)
  set F' : X → W := fun x => if hx : x ∈ A then ⟨F x, hFMem x hx⟩ else 0
  have hF' : Tendsto F' u (𝓝 ⟨g, hgMemW⟩) := by
    refine tendsto_subtype_rng.2 (hFg.congr' (hEventuallyA.mono fun x hx => ?_))
    simp [F', hx]
  set b := Module.finBasis ℂ W
  have hBasisExpand : ∀ (h : W) (y : X), (h : X → ℂ) y = ∑ i, b.equivFun h i * (b i : X → ℂ) y := by
    intro h y
    have hsum := congrArg (fun k : W => (k : X → ℂ) y) (b.sum_equivFun h)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
    exact hsum.symm
  have hc : Continuous b.equivFun := LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap
  have hdiag : Tendsto (fun x => ((F' x : W) : X → ℂ) x) u (𝓝 (g x₀)) := by
    have hsum : Tendsto (fun x => ∑ i, b.equivFun (F' x) i * (b i : X → ℂ) x) u
        (𝓝 (∑ i, b.equivFun ⟨g, hgMemW⟩ i * (b i : X → ℂ) x₀)) := by
      refine tendsto_finsetSum _ fun i _ => Tendsto.mul ?_ ?_
      · exact ((continuous_apply i).comp hc).continuousAt.tendsto.comp hF'
      · have hBasisMem : (b i : X → ℂ) ∈ U.boundedStepPoints φ := hSpanEq ▸ (b i).2
        exact ((hcont _ hBasisMem.1) x₀ hxMem).tendsto.mono_left hLeNhds
    rw [show g x₀ = _ from hBasisExpand ⟨g, hgMemW⟩ x₀]
    exact hsum.congr fun x => (hBasisExpand _ _).symm
  refine ⟨g, (show g ∈ U.boundedStepPoints φ from hSpanEq ▸ hgMemW).1, fun x hx => (hgMem x).1 hx, ?_⟩
  have hTendsto : Tendsto G u (𝓝 (G x₀)) := (hG x₀ hxMem).tendsto.mono_left hLeNhds
  have hsq : Tendsto (fun x => ‖((F' x : W) : X → ℂ) x‖ ^ 2) u (𝓝 (‖g x₀‖ ^ 2)) := hdiag.norm.pow 2
  refine le_of_tendsto_of_tendsto hTendsto hsq (hEventuallyA.mono fun x hx => ?_)
  simp only [F', dite_eq_left, hx, F, Set.indicator_of_mem (hA hx)]
  exact hfG x hx

end ArithmeticCore.MilnorWood2.ArithmeticModel
