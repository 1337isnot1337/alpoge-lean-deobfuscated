/- Reading edition
Shows principal coverings restrict to subsets, punctured discs of Puiseux type are open
neighborhoods, and cusp chart maps are adapted, giving the shrink bound stage.
-/

import P.GeometricBounds.O.OrderedLevelStageInterfaces

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.OrderedLevels
open _root_.ArithmeticCore.MilnorWood2.Order

private theorem principalCover_mono {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω Ω' : Set X} (h : IsPrincipalCoverOn G π Ω) (hSubset60 : Ω' ⊆ Ω) : IsPrincipalCoverOn G π Ω' where
  covering := h.covering.mono hSubset60
  cont := h.cont
  inv := h.inv
  surj x hx := h.surj x (hSubset60 hx)
  trans z z' hz hRel37 := h.trans z z' (hSubset60 hz) hRel37

private theorem punctured_disc_open_mem {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    IsOpen (puncturedRootDisc e r) ∧ puncturedRootDisc e r ∈ 𝓝[≠] (0 : ℂ) := by
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow e
  refine ⟨isOpen_ne.inter (isOpen_lt hc continuous_const), inter_mem_nhdsWithin _ ?_⟩
  exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [zero_pow he.ne'] using hr))

private theorem meromorphic_at_zero_branch_map (β : Option ℂ) (e : ℕ) : MeromorphicAt (puiseuxCoord β e) 0 := by
  cases β with
  | none => exact ((MeromorphicAt.id 0).pow e).inv
  | some b => exact (analyticAt_const.add ((analyticAt_id).pow e)).meromorphicAt

private theorem adapted_of_cusp_charts {X : Type} [TopologicalSpace X] {C C' : BranchedDomain X 1} (hp : C'.p = C.p)
    (hSubset60 : C'.Ω ⊆ C.Ω) {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (hChart21 : C'.HasCuspCharts β e σ r) (i : Fin k) : C.IsMeromorphicPuncturedDisk (σ i) := by
  obtain ⟨hr, -, hi, -⟩ := hChart21
  obtain ⟨he, -, hcont, hmaps⟩ := hi i
  obtain ⟨hopen, hmem⟩ := punctured_disc_open_mem he hr
  refine ⟨?_, fun j => ?_⟩
  · filter_upwards [hmem] with t ht
    exact ⟨hcont.continuousAt (hopen.mem_nhds ht), hSubset60 (hmaps t ht).1⟩
  · rw [Subsingleton.elim j 0]
    refine (meromorphic_at_zero_branch_map (β i) (e i)).congr ?_
    filter_upwards [hmem] with t ht
    rw [← hp]
    exact ((hmaps t ht).2).symm

theorem shrink_bound_step : ShrinkBoundStep := by
  intro hAddLaws hShrink shrink connectionStage X Z G T _ _ _ _ _ _ C π c s ψ L hC hPrincipal hwSpec hc hψ hL hs hStabNe hAlong
  have hB : {t | ¬HasNonzeroLiftOnFiber C π s (point2 t)}.Finite := hShrink X Z G C π s L hC hPrincipal hL hs hStabNe
  obtain ⟨Δ', hShrinkSpec, -, hModelBound⟩ := shrink X C _ hC hB
  set C' : BranchedDomain X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬HasNonzeroLiftOnFiber C π s (point2 t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  obtain ⟨hL', hLBound⟩ := hModelBound L hL
  obtain ⟨hψ', hPsiBound⟩ := hModelBound ψ hψ
  have hcont : ∀ φ, C'.IsAdmissibleFunction φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((hAddLaws.hData27 1 X C' hShrinkSpec).2.2.2.2.2.2.2.2 φ hφ).1
  have hStage : IsPositivitySetup G C' π c s L := by
    refine ⟨hShrinkSpec, principalCover_mono hPrincipal hsub, hwSpec, hc, ?_, hcont L hL', ?_⟩
    · exact ⟨fun O σ hσ => hs.1 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hsub (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩,
        hs.2.imp fun K hK x hx => hK x (hsub hx)⟩
    · intro ξ x hx
      have hA : HasNonzeroLiftOnFiber C π s (point2 (C.p x 0)) := by
        by_contra h
        exact hx.1.2 h
      have hPointEq : C.p x = point2 (C.p x 0) := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      exact hA x ⟨hx.1.1, hPointEq⟩
  obtain ⟨k, β, e, σ, r₀, hChart21⟩ := hAddLaws.top_and_neg_decomposition X C' hShrinkSpec
  have hE := hAddLaws.restrictAux X C' k β e σ r₀ hShrinkSpec hChart21
  choose a ha using fun i => hE.2.2.2.1 ψ i hψ'
  have hShiftSpec : ∀ i, HasLocalMonodromyProperty G π (σ i) (HasIteratedTranslation c (-a i)) := fun i =>
    hAlong (σ i) (a i) (adapted_of_cusp_charts (C := C) (C' := C') rfl hsub hChart21 i) (ha i)
  have hDegreeL : C'.HasLogarithmicFiberSumGrowth L (C'.degree3 L) := ((hAddLaws.degree X C' hShrinkSpec).2.2.2.2 L hL').1
  have hbound := connectionStage X Z G T C' π c s L (C'.degree3 L) k β e σ r₀ (fun i => -a i) hStage hDegreeL hChart21 hShiftSpec
  have hDegreePsi : C'.degree3 ψ = -∑ i, a i :=
    (hAddLaws.degree X C' hShrinkSpec).1 _ _ (hE.2.2.2.2.1 ψ a (hcont _ hψ') ha)
  rw [← hPsiBound, ← hLBound, hDegreePsi]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end ArithmeticCore.MilnorWood2.OrderedLevels
