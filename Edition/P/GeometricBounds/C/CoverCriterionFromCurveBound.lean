/- Reading edition
Restricts holomorphic data along complex lines joining two points, checking discriminant
evaluation, fiber membership and pullback holomorphy, to derive a covering criterion from
a bound on curves.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec normSq2)

private theorem principal_cover_on_of_univ {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω : Set X} (h : IsPrincipalCoverOn G π univ) : IsPrincipalCoverOn G π Ω where
  covering := fun x _ => h.covering x (mem_univ x)
  cont := h.cont
  inv := h.inv
  surj := fun x _ => h.surj x (mem_univ x)
  trans := fun z z' _ hz' => h.trans z z' (mem_univ _) hz'

private theorem nonvanishing_near_cusp_of_growth {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {φ : X → ℝ}
    (h : U.IsDifferenceOfLogWeights φ) : U.IsAdmissibleFunction φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem eval_joined_rays_discriminant {X : Type} {n : ℕ} (U : BranchedDomain X (n + 1)) (L : ComplexVec (n + 1) × ComplexVec (n + 1))
    (s : ℂ) : MvPolynomial.eval (point2 s) (U.joinedRays L).Δ = MvPolynomial.eval (L.1 + s • L.2) U.Δ := by
  simp only [BranchedDomain.joinedRays, MvPolynomial.aeval_eq_bind₁]
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  congr 1
  show _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _
  congr 1
  funext i
  simp [point2, mul_comm]

private theorem mem_fiber_of_mem_joined_rays_fiber {X : Type} {n : ℕ} {U : BranchedDomain X (n + 1)}
    {L : ComplexVec (n + 1) × ComplexVec (n + 1)} {s : ℂ} {x : X} (hx : x ∈ (U.joinedRays L).stableLead (point2 s)) :
    x ∈ U.stableLead (L.1 + s • L.2) := by
  obtain ⟨⟨hxMem, hxL⟩, hxs⟩ := hx
  have hs : U.p x (Fin.last n) = s := congrFun hxs 0
  refine ⟨hxMem, ?_⟩
  show U.p x = L.1 + s • L.2
  rw [← hs]
  exact hxL

private theorem holomorphic_pull_joined_rays {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
    (frame : PrincipalCoverLocalSections) {n : ℕ} (U : BranchedDomain X (n + 1)) (π : Z → X) (L : ComplexVec (n + 1) × ComplexVec (n + 1))
    (hU : U.IsFiniteCover) (hπ : IsPrincipalCoverOn G π U.Ω) {f : Z → ℂ} (hf : (U.pull π).IsRegularAlong f) :
    ((U.joinedRays L).pull π).IsRegularAlong f := by
  have hfr := frame (n + 1) X Z G U π hU hπ
  intro O' σ hσ ξ hξ
  obtain ⟨hOOpen, hSigmaHolo, hSigmaSpec⟩ := hσ
  obtain ⟨⟨hSigmaXiMem, hLineProps⟩, hp⟩ := hSigmaSpec ξ hξ
  obtain ⟨O, τ, hτ, hO, hTauSpec⟩ := hfr.2.2.1 (σ ξ) hSigmaXiMem
  have hloc := (hfr.2.1 O τ hτ).2.2 _ hO
  rw [hTauSpec] at hloc
  have hProjEq : U.p (π (σ ξ)) (Fin.last n) = ξ 0 := congrFun hp 0
  have hA : L.1 + ξ 0 • L.2 = U.p (π (σ ξ)) := by rw [← hProjEq]; exact hLineProps.symm
  have hLineDiff : Differentiable ℂ fun ζ : ComplexVec 1 => L.1 + ζ 0 • L.2 := by fun_prop
  have ht : Tendsto σ (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (σ ξ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hSigmaHolo.continuousAt (hOOpen.mem_nhds hξ),
      Filter.mem_of_superset (hOOpen.mem_nhds hξ) fun ζ hζ => (hSigmaSpec ζ hζ).1.1⟩
  have heq : (f ∘ σ) =ᶠ[𝓝 ξ] (f ∘ τ) ∘ fun ζ : ComplexVec 1 => L.1 + ζ 0 • L.2 := by
    filter_upwards [ht.eventually hloc, hOOpen.mem_nhds hξ] with ζ h1 h2
    obtain ⟨⟨-, hLineEq⟩, hParamEq⟩ := hSigmaSpec ζ h2
    have hProjEq2 : U.p (π (σ ζ)) (Fin.last n) = ζ 0 := congrFun hParamEq 0
    have hLineProj : L.1 + ζ 0 • L.2 = U.p (π (σ ζ)) := by rw [← hProjEq2]; exact hLineEq.symm
    simp only [Function.comp_apply, hLineProj]
    exact congrArg f h1.symm
  have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ fun ζ : ComplexVec 1 => L.1 + ζ 0 • L.2) ξ :=
    ((hf O τ hτ).differentiableAt (hτ.1.mem_nhds (hA ▸ hO))).comp ξ (hLineDiff ξ)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

theorem cover_criterion_from_curve_bound : CoverCriterionFromCurveBound := by
  intro additionLaws pull frame derivToDual hGeneric hSatLift d A n X _ U y L c hU hBaseRel hL hc hZeros
  have hinj : ∀ x, Function.Injective (y x) := fun x => (hBaseRel.2.1 x).1
  obtain ⟨Z, _, _, π, ι, hP⟩ := (pull (d + 2) X y hBaseRel.1 hinj).2 A
  have hπ : IsPrincipalCoverOn A.G π U.Ω := principal_cover_on_of_univ hP.1
  obtain ⟨f, hf, z₀, hz₀, hfz₀⟩ := derivToDual (n + 1) (d + 2) A X Z U y π ι L c hU hBaseRel.1 hinj hP hL hc hZeros
  obtain ⟨O, hOo, hOProp, hO⟩ := hGeneric (n + 1) X Z A.G U π f hU hπ hf.1 ⟨z₀, hz₀, hfz₀⟩
  have hLineProps := additionLaws.line n
  refine ((hLineProps.2.2.1 O hOo hOProp).and_eventually (hLineProps.2.2.2.2.2 X U hU.1)).mono ?_
  rintro l ⟨⟨s, hs⟩, hLFirst, -, -, hMinC, -, hLBound, -, -⟩
  have hsum : HasWeightedFiberBound (U.joinedRays l) π f L := by
    refine ⟨holomorphic_pull_joined_rays frame U π l hU.1 hπ hf.1, ?_⟩
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨C, fun x hx => hC x hx.1⟩
  refine hSatLift d A X Z (U.joinedRays l) y π ι f L hLFirst ⟨hBaseRel.1, hBaseRel.2.1, fun i => hMinC _ (hBaseRel.2.2 i)⟩ hP
    (hLBound L (nonvanishing_near_cusp_of_growth hL)) hsum ⟨s, ?_, fun x hx => (hO _ hs).2 x (mem_fiber_of_mem_joined_rays_fiber hx)⟩
  show MvPolynomial.eval (point2 s) (U.joinedRays l).Δ ≠ 0
  rw [eval_joined_rays_discriminant]
  exact (hO _ hs).1

end ArithmeticCore.MilnorWood2.Order
