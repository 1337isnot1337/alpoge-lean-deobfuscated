/- Reading edition
Relates discriminants and fibers of ray-restricted coverings to the original ones,
transfers holomorphy through pullbacks, and converts monodromy along tower levels into the
tower bound stage.
-/

import P.GeometricBounds.O.OrderedLevelStageInterfaces

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.OrderedLevels
open Hyperbolic2 (ComplexVec normSq2)
open _root_.ArithmeticCore.MilnorWood2.Order

private theorem principalCover_of_univ {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω : Set X} (h : IsPrincipalCoverOn G π univ) : IsPrincipalCoverOn G π Ω where
  covering := fun x _ => h.covering x (mem_univ x)
  cont := h.cont
  inv := h.inv
  surj := fun x _ => h.surj x (mem_univ x)
  trans := fun z z' _ hz' => h.trans z z' (mem_univ _) hz'

private theorem nonvanishing_near_cusp_of_admissible2 {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {φ : X → ℝ}
    (h : U.IsDifferenceOfLogWeights φ) : U.IsAdmissibleFunction φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem eval_joinedRays_disc {X : Type} {n : ℕ} (U : BranchedDomain X (n + 1)) (L : ComplexVec (n + 1) × ComplexVec (n + 1))
    (s : ℂ) : MvPolynomial.eval (point2 s) (U.joinedRays L).Δ = MvPolynomial.eval (L.1 + s • L.2) U.Δ := by
  simp only [BranchedDomain.joinedRays, MvPolynomial.aeval_eq_bind₁]
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  congr 1
  show _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _
  congr 1
  funext i
  simp [point2, mul_comm]

private theorem mem_fiber_of_joinedRays {X : Type} {n : ℕ} {U : BranchedDomain X (n + 1)}
    {L : ComplexVec (n + 1) × ComplexVec (n + 1)} {s : ℂ} {x : X} (hx : x ∈ (U.joinedRays L).stableLead (point2 s)) :
    x ∈ U.stableLead (L.1 + s • L.2) := by
  obtain ⟨⟨hxMem, hxL⟩, hxs⟩ := hx
  have hs : U.p x (Fin.last n) = s := congrFun hxs 0
  refine ⟨hxMem, ?_⟩
  show U.p x = L.1 + s • L.2
  rw [← hs]
  exact hxL

private theorem holomorphic_pull_joinedRays {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
    (frame : PrincipalCoverLocalSections) {n : ℕ} (U : BranchedDomain X (n + 1)) (π : Z → X) (L : ComplexVec (n + 1) × ComplexVec (n + 1))
    (hU : U.IsFiniteCover) (hπ : IsPrincipalCoverOn G π U.Ω) {f : Z → ℂ} (hf : (U.pull π).IsRegularAlong f) :
    ((U.joinedRays L).pull π).IsRegularAlong f := by
  have hfr := frame (n + 1) X Z G U π hU hπ
  intro O' σ hσ ξ hξ
  obtain ⟨hOOpen, hSigmaHolo, hSigmaSpec⟩ := hσ
  obtain ⟨⟨hSigmaXiMem, hLine5⟩, hp⟩ := hSigmaSpec ξ hξ
  obtain ⟨O, τ, hτ, hO, hTauSpec⟩ := hfr.2.2.1 (σ ξ) hSigmaXiMem
  have hloc := (hfr.2.1 O τ hτ).2.2 _ hO
  rw [hTauSpec] at hloc
  have hProjEq : U.p (π (σ ξ)) (Fin.last n) = ξ 0 := congrFun hp 0
  have hA : L.1 + ξ 0 • L.2 = U.p (π (σ ξ)) := by rw [← hProjEq]; exact hLine5.symm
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

private theorem monodromy_of_tower_proj {X : Type} [TopologicalSpace X] (A : TowerConstants2 X) (i : ℕ) (σ : ℂ → A.recursiveStep i) (m : ℝ)
    (h : A.EventuallyMonodromySatisfies (A.proj i ∘ σ) (A.IsPowerTranslation m)) :
    HasLocalMonodromyProperty (A.N i) (Quotient.mk'' : A.Z → A.recursiveStep i) σ (HasIteratedTranslation A.c m) := by
  filter_upwards [h] with r hr γ hγ hGammaConj g hg
  obtain ⟨l, hl, b, hb⟩ := hr γ hγ (fun θ hθ => by
    show A.proj i (Quotient.mk'' (γ θ)) = A.proj i (σ (circleMap 0 r θ))
    rw [hGammaConj θ hθ]) (g : A.G) hg
  refine ⟨l, hl, b, fun t => ?_⟩
  show A.c t (((g ^ l : A.N i) : A.G) • b) = _
  rw [Subgroup.coe_pow]
  exact hb t

theorem tower_bound_step : TowerBoundStep := by
  intro hAdditionLaws frame hGeneric levels hLiftCurves hSaturatedLift hDerivDual n X _ U A ψ hU hψ hMeasure i k V L c hV hmaps hMinConjHeight hL hc hZeros
  have : Nonempty A.T := ⟨A.t₀⟩
  have hLevels := levels X A i
  have hcont : Continuous (A.proj i) := hLevels.2.2.1.continuous
  have hP : IsPrincipalCoverOn (A.N i) (Quotient.mk'' : A.Z → A.recursiveStep i) univ := hLevels.2.2.2.1
  have hπ : IsPrincipalCoverOn (A.N i) (Quotient.mk'' : A.Z → A.recursiveStep i) V.Ω := principalCover_of_univ hP
  have hPsiProj : V.IsAdmissibleFunction (ψ ∘ A.proj i) :=
    ((hLiftCurves n X U hU).2 (k + 1) (A.recursiveStep i) V (A.proj i) hV.1 hcont.continuousOn hmaps hMinConjHeight).2.2.2 ψ hψ
  obtain ⟨f, hf, z₀, hz₀, hfz₀⟩ := hDerivDual X A i (k + 1) V L c hV hL hc hZeros
  obtain ⟨O, hOo, hMemO, hO⟩ := hGeneric (k + 1) (A.recursiveStep i) A.Z (A.N i) V Quotient.mk'' f hV hπ hf.1 ⟨z₀, hz₀, hfz₀⟩
  have hLine5 := hAdditionLaws.line k
  refine ((hLine5.2.2.1 O hOo hMemO).and_eventually (hLine5.2.2.2.2.2 (A.recursiveStep i) V hV.1)).mono ?_
  rintro l ⟨⟨s, hs⟩, hBase, -, -, hMinC, -, hAux, -, -⟩
  have hsum : HasWeightedFiberBound (V.joinedRays l) Quotient.mk'' f L := by
    refine ⟨holomorphic_pull_joinedRays frame V Quotient.mk'' l hV.1 hπ hf.1, ?_⟩
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨C, fun x hx => hC x hx.1⟩
  have hProjComp : ∀ σ, (V.joinedRays l).IsMeromorphicPuncturedDisk σ → U.IsMeromorphicPuncturedDisk (A.proj i ∘ σ) :=
    ((hLiftCurves n X U hU).2 1 (A.recursiveStep i) (V.joinedRays l) (A.proj i) hBase hcont.continuousOn
      (fun x hx => hmaps hx.1) fun j => hMinC _ (hMinConjHeight j)).1
  refine hSaturatedLift (A.recursiveStep i) A.Z (A.N i) A.T (V.joinedRays l) Quotient.mk'' A.c f (ψ ∘ A.proj i) L hBase
    (principalCover_of_univ hP) A.orderLaws (fun g s t => A.compose2 g s t) (hAux _ hPsiProj) (hAux L (nonvanishing_near_cusp_of_admissible2 hL))
    hsum ⟨s, ?_, fun x hx => (hO _ hs).2 x (mem_fiber_of_joinedRays hx)⟩
    fun σ a hσ ha => monodromy_of_tower_proj A i σ (-a) (hMeasure (A.proj i ∘ σ) a (hProjComp σ hσ) ha)
  show MvPolynomial.eval (point2 s) (V.joinedRays l).Δ ≠ 0
  rw [eval_joinedRays_disc]
  exact (hO _ hs).1

end ArithmeticCore.MilnorWood2.OrderedLevels
