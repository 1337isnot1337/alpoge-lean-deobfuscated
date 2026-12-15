/- Reading edition
Proves pulled-back charts invert and sections are determined by local representatives,
then combines these to show pullback maps between models are mutually inverse.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace ProjectiveVarieties2.OperatorModel
namespace EstimateFacts
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : FormFiberModel n V} {Z₀ Z : KahlerManifold n}

theorem pullChart_symm_pullChart (Φ : Z₀.M ≃ₜ Z.M) (c : ComplexChart n Z.M) : pullbackChart Φ.symm (pullbackChart Φ c) = c :=
  OpenPartialHomeomorph.ext _ _ (fun x => congrArg c (Φ.apply_symm_apply x)) (fun y => Φ.apply_symm_apply (c.symm y))
    (Set.ext fun x => ⟨fun h => Φ.apply_symm_apply x ▸ h.2.2, fun h => ⟨trivial, trivial, by
      show Φ (Φ.symm x) ∈ c.source
      rwa [Φ.apply_symm_apply]⟩⟩)

theorem mem_pullbackChart_source (Φ : Z₀.M ≃ₜ Z.M) {c : ComplexChart n Z.M} {x : Z₀.M} (h : Φ x ∈ c.source) : x ∈ (pullbackChart Φ c).source := ⟨trivial, h⟩
theorem mem_pullbackChart_target (Φ : Z₀.M ≃ₜ Z.M) {c : ComplexChart n Z.M} {y : E n} (h : y ∈ c.target) : y ∈ (pullbackChart Φ c).target := ⟨h, trivial⟩

theorem section_eq_of_rep_eq (C : ChartAnalysisLaws) (K : SectionHilbertModel G Z) {s s' : K.S}
    (h : ∀ x, ∃ c, IsOrientedSmoothChart c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) : s = s' :=
  K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    rw [(((C.D2 n V G Z).1 (K.ι s) x).2 c hc hx).1, (((C.D2 n V G Z).1 (K.ι s') x).2 c hc hx).1, e])

theorem section_eq_of_pull_rep_eq (C : ChartAnalysisLaws) (K₀ : SectionHilbertModel G Z₀) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : PullbackChartsSmooth Φ) {s s' : K₀.S}
    (h : ∀ c, IsOrientedSmoothChart c → ∀ y ∈ c.target, G.rep (K₀.ι s) (pullbackChart Φ c) y = G.rep (K₀.ι s') (pullbackChart Φ c) y) : s = s' :=
  section_eq_of_rep_eq C K₀ fun x => ⟨_, hΦ (Φ x), mem_pullbackChart_source Φ (mem_chart_source _ _),
    h _ ((C.D1 n Z).1 _ (Z.holomorphic (Φ x))).1 _ (mem_chart_target _ _)⟩

theorem left (C : ChartAnalysisLaws) {K₀ : SectionHilbertModel G Z₀} {K : SectionHilbertModel G Z} {Φ : Z₀.M ≃ₜ Z.M} (hΦ : PullbackChartsSmooth Φ) {e : K.S →L[ℂ] K₀.S}
    {e' : K₀.S →L[ℂ] K.S} (he : SectionsTransport K₀ K Φ e) (hPullback10 : SectionsTransport K K₀ Φ.symm e') (u : K.S) : e' (e u) = u :=
  section_eq_of_rep_eq C K fun z => by
    have hc := ((C.D1 n Z).1 _ (Z.holomorphic z)).1
    have h := hPullback10 _ (hΦ z) (e u) _ (mem_pullbackChart_target Φ (mem_chart_target (E n) z))
    rw [pullChart_symm_pullChart, he _ hc u _ (mem_chart_target (E n) z)] at h
    exact ⟨_, hc, mem_chart_source _ _, h⟩

theorem rep_action_eq_chartOperator (C : ChartAnalysisLaws) {K : SectionHilbertModel G Z} {X : K.S →L[ℂ] K.S} {a : Z.M → V →L[ℂ] V} (h : K.IntertwinesPointwise X a) {c : ComplexChart n Z.M}
    (hc : IsOrientedSmoothChart c) {y : E n} (hy : y ∈ c.target) (s : K.S) : G.rep (K.ι (X s)) c y = G.chartOperator a c y (G.rep (K.ι s) c y) := by
  rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
  exact (((C.auxInput10 n V G Z).2.1 c hc y hy).1 a).2.1 _

theorem indexWeight (C : ChartAnalysisLaws) (K : SectionHilbertModel G Z) {c : ComplexChart n Z.M} (hc : IsOrientedSmoothChart c) {y : E n} (hy : y ∈ c.target) (s : K.S) :
    G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) := by
  have h : K.IntertwinesPointwise K.P.h fun _ => G.h := (C.PointwiseActionOperators n V G Z K).1 _
    ((C.auxInput10 n V G Z).2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [rep_action_eq_chartOperator C h hc hy, ((C.auxInput10 n V G Z).2.1 c hc y hy).2.2.1]

theorem rep_d_eq_fullOperator (C : ChartAnalysisLaws) (K : SectionHilbertModel G Z) {c : ComplexChart n Z.M} (hc : IsOrientedSmoothChart c) {y : E n} (hy : y ∈ c.target) (s : K.S) :
    G.rep (K.ι (K.d s)) c y = G.fullOperator (G.rep (K.ι s) c) y := by
  rw [K.d_eq]
  exact (((C.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c hc y hy).2

omit [FiniteDimensional ℂ V] in
theorem d_congr_of_eventuallyEq {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.fullOperator f y = G.fullOperator f' y := by
  have e : fderiv ℝ f y = fderiv ℝ f' y := h.fderiv_eq
  simp only [FormFiberModel.fullOperator, FormFiberModel.delOp, FormFiberModel.zerothOrderOp, holomorphicPartial, antiholomorphicPartial, e]
end EstimateFacts

open EstimateFacts in
theorem pullback_iso_of_hypotheses : ChartAnalysisLaws → TransportIsometryExists → transportMultiplicationOperators := by
  intro C hC n V _ _ _ G Z K Z₀ K₀ Φ hΦ e e' he hPullback10
  obtain ⟨hData, hb⟩ := (C.seriesInput n Z₀ Z Φ).1 hΦ
  have hLeftInv : ∀ u, e (e' u) = u := left C hData hPullback10 he
  refine ⟨⟨rfl, left C hΦ he hPullback10, hLeftInv, fun u => ?_, fun u => ?_, fun u v => ?_⟩, fun X a hX c c₀ hc hc₀ x hx hx' s => ?_⟩
  · refine section_eq_of_pull_rep_eq C K₀ hΦ fun c hc y hy => (he c hc _ y hy).trans ((rep_d_eq_fullOperator C K hc hy u).trans
      (Eq.trans ?_ (rep_d_eq_fullOperator C K₀ (hb c hc) (mem_pullbackChart_target Φ hy) (e u)).symm))
    exact d_congr_of_eventuallyEq (eventually_of_mem (c.open_target.mem_nhds hy) fun z hz => (he c hc u z hz).symm)
  · refine section_eq_of_pull_rep_eq C K₀ hΦ fun c hc y hy => ?_
    rw [he c hc _ y hy, indexWeight C K hc hy, indexWeight C K₀ (hb c hc) (mem_pullbackChart_target Φ hy), he c hc u y hy]
  · obtain ⟨e₁, h1, h2⟩ := hC n V G Z K Z₀ K₀ Φ hΦ
    have h3 : ∀ u, e u = e₁ u := fun u => section_eq_of_pull_rep_eq C K₀ hΦ fun c hc y hy => (he c hc u y hy).trans (h1 c hc u y hy).symm
    rw [h3, h3, h2]
  · have hy := c.map_source hx'
    have h1 : G.rep (K₀.ι (e (X (e' s)))) c₀ (c₀ x) =
        G.Γ (translateWitt c₀ (pullbackChart Φ c) (c₀ x)) (G.rep (K₀.ι (e (X (e' s)))) (pullbackChart Φ c) (c (Φ x))) :=
      (((C.D2 n V G Z₀).1 _ x).2 c₀ hc₀ hx).2 _ (hb c hc) (mem_pullbackChart_source Φ hx')
    have h2 : G.rep (K₀.ι s) (pullbackChart Φ c) (c (Φ x)) = G.Γ (translateWitt (pullbackChart Φ c) c₀ (c (Φ x))) (G.rep (K₀.ι s) c₀ (c₀ x)) :=
      (((C.D2 n V G Z₀).1 _ x).2 _ (hb c hc) (mem_pullbackChart_source Φ hx')).2 c₀ hc₀ hx
    rw [he c hc _ _ hy, rep_action_eq_chartOperator C hX hc hy, ← he c hc (e' s) _ hy, hLeftInv, h2] at h1
    exact h1

end ProjectiveVarieties2.OperatorModel
