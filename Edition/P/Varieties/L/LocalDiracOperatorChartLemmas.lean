/- Reading edition
Shows the chart differential operator depends only on germs and vanishes on zero, with a
chart neighbourhood lemma, combining these into a derived structural statement.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle

set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel

namespace GeneratorSystem
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V)

theorem dbar_congr_of_eventuallyEq2 {f g : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] g) : G.fullOperator f y = G.fullOperator g y := by
  simp only [FormFiberModel.fullOperator, FormFiberModel.delOp, FormFiberModel.zerothOrderOp, holomorphicPartial, antiholomorphicPartial, h.fderiv_eq]

theorem dbar_const_zero (y : E n) : G.fullOperator (fun _ => 0) y = 0 := by
  simp [FormFiberModel.fullOperator, FormFiberModel.delOp, FormFiberModel.zerothOrderOp, holomorphicPartial, antiholomorphicPartial]

theorem eventually_mem_target_symm_mem {M : Type} [TopologicalSpace M] (c : ComplexChart n M) {x : M} (hx : x ∈ c.source) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 (c x), z ∈ c.target ∧ c.symm z ∈ U := by
  have h1 : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source hx)
  have h2 : U ∈ 𝓝 (c.symm (c x)) := by rwa [c.left_inv hx]
  exact (show ∀ᶠ z in 𝓝 (c x), z ∈ c.target from c.open_target.mem_nhds (c.map_source hx)).and (h1 h2)

end GeneratorSystem

open GeneratorSystem in
theorem bundleChartLaws_of_laws : BaseLaws2 → HolomorphicChartLaws → BundleChartLaws := by
  intro l hC n V _ _ _ G Z
  obtain ⟨g1, g2, -⟩ := l.G2 n V G
  obtain ⟨c1, c2, hChartAtlas, hChartCompat, -⟩ := hC n Z
  have hRepComp : ∀ A B v, G.Γ B (G.Γ A v) = G.Γ (A ∘L B) v := fun A B v => by rw [g2]; rfl
  have hRepId : ∀ v, G.Γ (ContinuousLinearMap.id ℝ (E n)) v = v := fun v => by rw [g1]; rfl
  have hChartOriented : ∀ x : Z.M, IsOrientedSmoothChart (chartAt (E n) x) := fun x => (c1 _ (Z.holomorphic x)).1
  have b : ∀ (u : Z.M → V) x (c : ComplexChart n Z.M), IsOrientedSmoothChart c → x ∈ c.source → u x = G.Γ (fromChartDeriv c (c x)) (G.rep u c (c x)) := by
    intro u x c hc hx
    rw [FormFiberModel.rep, hRepComp, (hChartAtlas c hc _ (c.map_source hx)).1, hRepId, c.left_inv hx]
  have t : ∀ (u : Z.M → V) x (c c' : ComplexChart n Z.M), IsOrientedSmoothChart c → x ∈ c.source → IsOrientedSmoothChart c' → x ∈ c'.source →
      G.rep u c (c x) = G.Γ (translateWitt c c' (c x)) (G.rep u c' (c' x)) := by
    intro u x c c' hc hx hc' hx'
    rw [FormFiberModel.rep, FormFiberModel.rep, hRepComp, (hChartCompat c c' hc hc' x ⟨hx, hx'⟩).2.2.1, c.left_inv hx, c'.left_inv hx']
  have hTransition : ∀ (u : Z.M → V) x (c c' : ComplexChart n Z.M), IsOrientedSmoothChart c → x ∈ c.source → IsOrientedSmoothChart c' → x ∈ c'.source →
      ContDiffAt ℝ ∞ (G.rep u c') (c' x) → ContDiffAt ℝ ∞ (G.rep u c) (c x) ∧
        G.fullOperator (G.rep u c) (c x) = G.Γ (translateWitt c c' (c x)) (G.fullOperator (G.rep u c') (c' x)) := by
    intro u x c c' hc hx hc' hx' h
    have e0 : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv hx)
    have e : G.rep u c =ᶠ[𝓝 (c x)] fun z => G.Γ (fderiv ℝ (c' ∘ c.symm) z) (G.rep u c' ((c' ∘ c.symm) z)) := by
      filter_upwards [eventually_mem_target_symm_mem c hx (c'.open_source.mem_nhds hx')] with z hz
      have := t u (c.symm z) c c' hc (c.map_target hz.1) hc' hz.2
      rw [c.right_inv hz.1] at this
      exact this
    obtain ⟨h1, h2⟩ := l.E2 n V G (G.rep u c') (c' ∘ c.symm) (c x) (hChartCompat c c' hc hc' x ⟨hx, hx'⟩).1 (by rw [e0]; exact h)
    refine ⟨h1.congr_of_eventuallyEq e, ?_⟩
    rw [dbar_congr_of_eventuallyEq2 G e, h2, e0]
    rfl
  have all : ∀ u : Z.M → V, (∀ x, ∃ c, IsOrientedSmoothChart c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) →
      ∀ c, IsOrientedSmoothChart c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (G.rep u c) y := by
    intro u h c hc y hy
    obtain ⟨c', hc', hx', h'⟩ := h (c.symm y)
    have := (hTransition u _ c c' hc (c.map_target hy) hc' hx' h').1
    rwa [c.right_inv hy] at this
  have two : ∀ u : Z.M → V, (∀ x, ∃ c, IsOrientedSmoothChart c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → IsLocallySmoothRep (G.rep u) := by
    intro u h x
    refine ⟨chartAt (E n) x, Z.holomorphic x, mem_chart_source _ x, ?_⟩
    filter_upwards [eventually_mem_target_symm_mem _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact all u h _ (hChartOriented x) z hz.1
  have three : ∀ u : Z.M → V, IsLocallySmoothRep (G.rep u) → ∀ c, IsOrientedSmoothChart c → ∀ y ∈ c.target,
      ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.standardPencilAt u) c y = G.fullOperator (G.rep u c) y := by
    intro u h c hc y hy
    have ha := all u fun x => by
      obtain ⟨c', h1, h2, h3⟩ := h x
      exact ⟨c', (c1 c' h1).1, h2, h3.self_of_nhds⟩
    refine ⟨ha c hc y hy, ?_⟩
    have := (hTransition u (c.symm y) c _ hc (c.map_target hy) (hChartOriented _) (mem_chart_source _ _)
      (ha _ (hChartOriented _) _ (mem_chart_target _ _))).2
    rw [c.right_inv hy] at this
    rw [this]
    rfl
  refine ⟨fun u x => ⟨?_, fun c hc hx => ⟨b u x c hc hx, fun c' hc' hx' => t u x c c' hc hx hc' hx'⟩⟩, two,
    fun u h => ⟨two _ fun x => ⟨chartAt (E n) x, hChartOriented x, mem_chart_source _ x, ?_⟩, three u h⟩, fun c K f hc hK hf => ?_⟩
  · rw [FormFiberModel.rep, (c2 x).1, hRepId, (chartAt (E n) x).left_inv (mem_chart_source _ x)]
  · obtain ⟨h1, h2, -⟩ := l.delBarIds n V G _ _ (three u h _ (hChartOriented x) _ (mem_chart_target _ x)).1
    refine (h1.add h2).congr_of_eventuallyEq ?_
    filter_upwards [eventually_mem_target_symm_mem _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact (three u h _ (hChartOriented x) z hz.1).2
  · have r : ∀ y ∈ c.target, G.rep (G.ext c f) c y = f y := by
      intro y hy
      rw [FormFiberModel.rep, FormFiberModel.ext, Set.indicator_of_mem (c.map_target hy), c.right_inv hy, hRepComp, (hChartAtlas c hc y hy).2.1, hRepId]
    have r' : ∀ x ∈ c.source, G.rep (G.ext c f) c =ᶠ[𝓝 (c x)] f := fun x hx => by
      filter_upwards [eventually_mem_target_symm_mem c hx univ_mem] with z hz
      exact r z hz.1
    have hImageClosed : IsClosed (c.symm '' K) := (hf.1.image_of_continuousOn (c.continuousOn_symm.mono hK)).isClosed
    have z : ∀ x ∉ c.source, G.rep (G.ext c f) (chartAt (E n) x) =ᶠ[𝓝 (chartAt (E n) x x)] fun _ => 0 := by
      intro x hx
      have hx' : (c.symm '' K)ᶜ ∈ 𝓝 x := hImageClosed.isOpen_compl.mem_nhds <| by
        rintro ⟨y, hy, rfl⟩
        exact hx (c.map_target (hK hy))
      filter_upwards [eventually_mem_target_symm_mem _ (mem_chart_source (E n) x) hx'] with w hw
      have : G.ext c f ((chartAt (E n) x).symm w) = 0 := by
        by_cases hs : (chartAt (E n) x).symm w ∈ c.source
        · rw [FormFiberModel.ext, Set.indicator_of_mem hs, hf.2.2 _ fun hk => hw.2 ⟨_, hk, c.left_inv hs⟩, map_zero]
        · rw [FormFiberModel.ext, Set.indicator_of_notMem hs]
      rw [FormFiberModel.rep, this, map_zero]
    have hRepProp : IsLocallySmoothRep (G.rep (G.ext c f)) := two _ fun x => by
      by_cases hx : x ∈ c.source
      · exact ⟨c, hc, hx, hf.2.1.contDiffAt.congr_of_eventuallyEq (r' x hx)⟩
      · exact ⟨_, hChartOriented x, mem_chart_source _ x, contDiffAt_const.congr_of_eventuallyEq (z x hx)⟩
    refine ⟨hRepProp, r, funext fun x => ?_⟩
    by_cases hx : x ∈ c.source
    · rw [b (G.standardPencilAt (G.ext c f)) x c hc hx, (three _ hRepProp c hc _ (c.map_source hx)).2, dbar_congr_of_eventuallyEq2 G (r' x hx), FormFiberModel.ext,
        Set.indicator_of_mem hx]
    · rw [FormFiberModel.standardPencilAt, dbar_congr_of_eventuallyEq2 G (z x hx), dbar_const_zero, FormFiberModel.ext, Set.indicator_of_notMem hx]

end ProjectiveVarieties2.OperatorModel
