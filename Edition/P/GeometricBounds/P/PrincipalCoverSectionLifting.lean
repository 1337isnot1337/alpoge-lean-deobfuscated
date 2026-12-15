/- Reading edition
Lifts continuous sections over convex open sets through covering maps and establishes
local inverse and group translation properties for pulled back sections.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec)

private lemma exists_lift_on_convex_open {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [Nonempty Z] {n : ℕ}
    {Ω : Set X} {π : Z → X} (hπ : IsCoveringMapOn π Ω) (hsurj : ∀ x ∈ Ω, ∃ z, π z = x) {O : Set (ComplexVec n)}
    (hO : IsOpen O) (hc : Convex ℝ O) {σ : ComplexVec n → X} (hσ : ContinuousOn σ O) (hMapsTo7 : ∀ ξ ∈ O, σ ξ ∈ Ω) :
    ∃ τ : ComplexVec n → Z, ContinuousOn τ O ∧ ∀ ξ ∈ O, π (τ ξ) = σ ξ := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨basePoint28, hMemO21⟩
  · exact ⟨fun _ => Classical.arbitrary Z, continuousOn_empty _, fun _ h => h.elim⟩
  have : ContractibleSpace O := hc.contractibleSpace ⟨basePoint28, hMemO21⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨z₀, hz₀⟩ := hsurj _ (hMapsTo7 basePoint28 hMemO21)
  let f : C(O, X) := ⟨O.domRestrict σ, hσ.domRestrict⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hπ.existsUnique_continuousMap_lifts f (a₀ := ⟨basePoint28, hMemO21⟩) hz₀ fun a => hMapsTo7 a a.2
  classical
  refine ⟨fun ξ => if h : ξ ∈ O then F ⟨ξ, h⟩ else z₀, ?_, fun ξ hξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext a
    simp [a.2]
  · simp only [hξ, dite_true]
    exact congrFun hF ⟨ξ, hξ⟩

private lemma pull_section_eventually_left_inverse {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
    {U : BranchedDomain X n} {π : Z → X} (hπ : IsCoveringMapOn π U.Ω) (hp : ContinuousOn U.p U.Ω)
    (hloc : ∀ O σ, U.IsLocalSection O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) {O : Set (ComplexVec n)}
    {τ : ComplexVec n → Z} (hτ : (U.pull π).IsLocalSection O τ) {ξ : ComplexVec n} (hξ : ξ ∈ O) :
    ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z := by
  obtain ⟨hO, hContinuous19, hτ⟩ := hτ
  have h₁ : π (τ ξ) ∈ U.Ω := (hτ ξ hξ).1
  have h₂ : U.p (π (τ ξ)) = ξ := (hτ ξ hξ).2
  have hσ : U.IsLocalSection O (π ∘ τ) :=
    ⟨hO, hπ.continuousOn.comp hContinuous19 fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  obtain ⟨e, he, rfl⟩ := hπ.isLocalHomeomorphOn (τ ξ) h₁
  have hTendstoE : Tendsto e (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝[U.Ω] (e (τ ξ))) :=
    (hπ.continuousAt h₁).continuousWithinAt.tendsto_nhdsWithin fun _ hz => hz
  have hTendstoP : Tendsto U.p (𝓝[U.Ω] (e (τ ξ))) (𝓝 ξ) := by
    simpa [ContinuousWithinAt, h₂] using hp _ h₁
  have hTendstoComp : Tendsto (fun z => τ (U.p (e z))) (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝 (τ ξ)) :=
    ((hContinuous19.continuousAt (hO.mem_nhds hξ)).tendsto).comp (hTendstoP.comp hTendstoE)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds he), hTendstoComp (e.open_source.mem_nhds he),
    hTendstoE.eventually (hloc O _ hσ ξ hξ), (hTendstoP.comp hTendstoE) (hO.mem_nhds hξ)] with z hz hz' hEq89 hEvalMem3
  exact e.injOn hz' hz hEq89

theorem principal_cover_local_sections : PrincipalCoverSectionsFromBoxEstimates := by
  intro hBoundary n X Z G _ _ _ _ U π hU hP
  obtain ⟨hpc, -, hsplit, hloc, -⟩ := hBoundary.hAddition3 n X U hU
  have hPullSection : ∀ O τ, (U.pull π).IsLocalSection O τ → U.IsLocalSection O (π ∘ τ) := fun O τ ⟨hO, hContinuous19, hτ⟩ =>
    ⟨hO, hP.covering.continuousOn.comp hContinuous19 fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  have hSmulSection : ∀ O τ (g : G), (U.pull π).IsLocalSection O τ → (U.pull π).IsLocalSection O fun ξ => g • τ ξ :=
    fun O τ g ⟨hO, hContinuous19, hτ⟩ => ⟨hO, (hP.cont g).comp_continuousOn hContinuous19, fun ζ hζ => by
      show π (g • τ ζ) ∈ U.Ω ∧ U.p (π (g • τ ζ)) = ζ
      rw [hP.inv]
      exact hτ ζ hζ⟩
  have hinv : ∀ O τ, (U.pull π).IsLocalSection O τ → ∀ ξ ∈ O, ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z :=
    fun O τ hτ ξ hξ => pull_section_eventually_left_inverse hP.covering hpc hloc hτ hξ
  have hlift : ∀ O : Set (ComplexVec n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
      ∃ τ : Fin U.indexWeight → ComplexVec n → Z, (∀ i, (U.pull π).IsLocalSection O (τ i)) ∧
        ∀ ξ ∈ O, BijOn (fun i => π (τ i ξ)) univ (U.stableLead ξ) := by
    intro O hO hc hΔ
    obtain ⟨σ, hσ, hbij⟩ := hsplit O hO hc hΔ
    rcases isEmpty_or_nonempty Z with hZ | hZ
    · have hOmegaEmpty : U.Ω = ∅ := eq_empty_of_forall_notMem fun x hx => (hP.surj x hx).elim fun z _ => hZ.elim z
      have hWeightZero : U.indexWeight = 0 := by simp [BranchedDomain.indexWeight, BranchedDomain.stableLead, hOmegaEmpty]
      have : IsEmpty (Fin U.indexWeight) := by rw [hWeightZero]; infer_instance
      refine ⟨isEmptyElim, isEmptyElim, fun ξ _ => ?_⟩
      rw [BranchedDomain.stableLead, hOmegaEmpty, empty_inter, univ_eq_empty_iff.mpr inferInstance]
      exact bijOn_empty _
    have h := fun i => exists_lift_on_convex_open hP.covering hP.surj hO hc (hσ i).2.1 fun ξ hξ => ((hσ i).2.2 ξ hξ).1
    choose τ hContinuous19 hTauEq10 using h
    refine ⟨τ, fun i => ⟨hO, hContinuous19 i, fun ξ hξ => ?_⟩, fun ξ hξ => (hbij ξ hξ).congr fun i _ => (hTauEq10 i ξ hξ).symm⟩
    show π (τ i ξ) ∈ U.Ω ∧ U.p (π (τ i ξ)) = ξ
    rw [hTauEq10 i ξ hξ]
    exact (hσ i).2.2 ξ hξ
  refine ⟨hlift, fun O τ hτ => ⟨hPullSection O τ hτ, fun g => hSmulSection O τ g hτ, hinv O τ hτ⟩, fun z hz => ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) _ (hU.2.1 (π z) hz)
    obtain ⟨τ, hτ, hbij⟩ := hlift _ Metric.isOpen_ball (convex_ball _ r) fun ξ hξ => hball hξ
    obtain ⟨i, -, hi⟩ := (hbij _ (Metric.mem_ball_self hr)).surjOn ⟨hz, rfl⟩
    have hi' : π (τ i (U.p (π z))) = π z := hi
    obtain ⟨g, hg, -⟩ := hP.trans (τ i (U.p (π z))) z (by rw [hi']; exact hz) hi'.symm
    exact ⟨_, _, hSmulSection _ _ g (hτ i), Metric.mem_ball_self hr, hg⟩
  · intro O τ O' τ' ξ hτ hτ' hξ hLim heq
    obtain ⟨g, hg, -⟩ := hP.trans (τ ξ) (τ' ξ) (hτ.2.2 ξ hξ).1 heq
    have hSmulLocal := hSmulSection O τ g hτ
    have ht : Tendsto (fun ζ => g • τ ζ) (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (τ' ξ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hg ▸ (hSmulLocal.2.1.continuousAt (hSmulLocal.1.mem_nhds hξ)).tendsto, ?_⟩
      filter_upwards [hSmulLocal.1.mem_nhds hξ] with ζ hζ using (hSmulLocal.2.2 ζ hζ).1
    refine ⟨g, ?_⟩
    filter_upwards [ht.eventually (hinv O' τ' hτ' ξ hLim), hSmulLocal.1.mem_nhds hξ] with ζ h₁ hζ
    have h₂ : U.p (π (g • τ ζ)) = ζ := (hSmulLocal.2.2 ζ hζ).2
    rwa [h₂] at h₁

end ArithmeticCore.MilnorWood2.Order
