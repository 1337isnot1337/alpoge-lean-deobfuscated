/- Reading edition
Combines meromorphic monodromy, exceptional fiber control, cover restriction and period
reduction to obtain the weighted height bound for integral points.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec normSq2)

private theorem principal_cover_on_of_univ2 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} (h : IsPrincipalCoverOn G π univ) (Ω : Set X) : IsPrincipalCoverOn G π Ω where
  covering := h.covering.mono (subset_univ Ω)
  cont := h.cont
  inv := h.inv
  surj x _ := h.surj x (mem_univ x)
  trans z z' _ hz := h.trans z z' (mem_univ _) hz

private theorem normalized_config_energy_bounded {X : Type} [TopologicalSpace X] {d : ℕ} (C : BranchedDomain X 1) (y : X → ComplexVec (d + 2))
    (hy : C.IsNormalizedConfiguration y) : C.IsLogSumOfSquares (energy y) := by
  refine ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ => ⟨?_, rfl⟩⟩
  show 0 < ∑ i, ‖y x i‖ ^ 2
  have h1 : ‖y x 1‖ ^ 2 = 1 := by rw [(hy.2.1 x).2.2]; simp
  calc (0 : ℝ) < ‖y x 1‖ ^ 2 := by rw [h1]; exact one_pos
    _ ≤ ∑ i, ‖y x i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)

theorem weighted_height_of_integral_point : EnergyDegreeBoundFromMonodromy := by
  intro additionLawsIff initialData5 shrinkStage shrink periodReduction d A X Z _ _ _ C y π ι s L hC hy hPolarized hL hs hStabNe
  have hGoodOmega : ∀ Ω, IsPrincipalCoverOn A.G π Ω := principal_cover_on_of_univ2 hPolarized.1
  have hB : {t | ¬HasNonzeroLiftOnFiber C π s (point2 t)}.Finite := shrinkStage X Z A.G C π s L hC (hGoodOmega _) hL hs hStabNe
  obtain ⟨Δ', hDeltaSub, hShrinkSpec, hModelBound⟩ := shrink X C _ hC hB
  set C' : BranchedDomain X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬HasNonzeroLiftOnFiber C π s (point2 t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  have hEnergyMem : C.IsAdmissibleFunction (energy y) := Submodule.subset_span (normalized_config_energy_bounded C y hy)
  obtain ⟨hL', hBoundAt⟩ := hModelBound L hL
  obtain ⟨hEnergySpec, hEnergyBound3⟩ := hModelBound _ hEnergyMem
  have hcont : ∀ φ, C'.IsAdmissibleFunction φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((additionLawsIff.hData27 1 X C' hDeltaSub).2.2.2.2.2.2.2.2 φ hφ).1
  have hModel : IsPositivitySetup A.G C' π A.c s L := by
    refine ⟨hDeltaSub, hGoodOmega _, A.orderLaws, A.compose2, ?_, hcont L hL', ?_⟩
    · exact ⟨fun O σ hσ => hs.1 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hsub (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩,
        hs.2.imp fun K hK x hx => hK x (hsub hx)⟩
    · intro ξ x hx
      have hA : HasNonzeroLiftOnFiber C π s (point2 (C.p x 0)) := by
        by_contra h
        exact hx.1.2 h
      have hPointEq : C.p x = point2 (C.p x 0) := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      exact hA x ⟨hx.1.1, hPointEq⟩
  obtain ⟨k, β, e, σ, r₀, hData⟩ := additionLawsIff.top_and_neg_decomposition X C' hDeltaSub
  have hE := additionLawsIff.restrictAux X C' k β e σ r₀ hDeltaSub hData
  choose a ha using fun i => hE.2.2.2.1 (energy y) i hEnergySpec
  have hComponentModel : ∀ i, HasLocalMonodromyShift A.G π A.c (σ i) (-a i) := by
    intro i
    have hMeromorphic : ∀ j, MeromorphicAt (fun t => (y ∘ σ i) t j) 0 := fun j =>
      (hE.2.1 _ (hShrinkSpec _ (hy.2.2 j)).1).mp (hShrinkSpec _ (hy.2.2 j)) i
    have key := initialData5 d A (y ∘ σ i) (a i) hMeromorphic
      (Filter.Eventually.of_forall fun t => ⟨(hy.2.1 _).1, (hy.2.1 _).2.1⟩) (ha i)
    unfold HasLocalMonodromyShift at key ⊢
    filter_upwards [key] with r hr γ hγ hGammaEq14 g hg
    refine hr (ι ∘ γ) (hPolarized.2.1.comp_continuousOn hγ) (fun θ hθ => ?_) g ?_
    · simp only [Function.comp]
      rw [hPolarized.2.2.2, hGammaEq14 θ hθ]
    · simp only [Function.comp]
      rw [hg, hPolarized.2.2.1]
  have : Nonempty A.T := ⟨A.t₀⟩
  have hDegreeL : C'.HasLogarithmicFiberSumGrowth L (C'.degree3 L) := ((additionLawsIff.degree X C' hDeltaSub).2.2.2.2 L hL').1
  have hbound := periodReduction X Z A.G A.T C' π A.c s L (C'.degree3 L) k β e σ r₀ (fun i => -a i) hModel hDegreeL
    hData hComponentModel
  have hEnergyEq2 : C'.degree3 (energy y) = -∑ i, a i :=
    (additionLawsIff.degree X C' hDeltaSub).1 _ _ (hE.2.2.2.2.1 (energy y) a (hcont _ hEnergySpec) ha)
  rw [← hEnergyBound3, ← hBoundAt, hEnergyEq2]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end ArithmeticCore.MilnorWood2.Order
