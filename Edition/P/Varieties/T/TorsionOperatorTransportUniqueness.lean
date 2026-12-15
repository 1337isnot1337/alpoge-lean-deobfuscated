/- Reading edition
Shows a compatible operator is uniquely determined by its chart representations under a
homeomorphism of models, and uses this to prove transport of torsion-compatible operators.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.U.UnitaryTraceAndNormEquality
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace ProjectiveVarieties2.OperatorModel
namespace FrameModel
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : FormFiberModel n V} {Z₀ Z : KahlerManifold n} {K₀ : SectionHilbertModel G Z₀} {K : SectionHilbertModel G Z}
  {Φ : Z₀.M ≃ₜ Z.M}

theorem conj_eq_of_local_agreement (d2 : BundleChartLaws) (d3 : endomorphismFieldRepresentation) {e : K.S →L[ℂ] K₀.S} {e' : K₀.S →L[ℂ] K.S} (he : SectionsTransport K₀ K Φ e) (r : ∀ u, e (e' u) = u)
    {X : K.S →L[ℂ] K.S} {X₀ : K₀.S →L[ℂ] K₀.S} {a : Z.M → V →L[ℂ] V} {a₀ : Z₀.M → V →L[ℂ] V} (hX : K.IntertwinesPointwise X a) (hCompatBase : K₀.IntertwinesPointwise X₀ a₀)
    (h : ∀ x, ∃ c : ComplexChart n Z.M, IsOrientedSmoothChart c ∧ IsOrientedSmoothChart (pullbackChart Φ c) ∧ Φ x ∈ c.source ∧ G.chartOperator a c (c (Φ x)) = G.chartOperator a₀ (pullbackChart Φ c) (c (Φ x))) :
    conjugateOp e e' X = X₀ := by
  have key : ∀ s, e (X s) = X₀ (e s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c, sc, hc2, m, q⟩ := h x
    have m₀ : x ∈ (pullbackChart Φ c).source := ⟨trivial, m⟩
    have t : c (Φ x) ∈ c.target := c.map_source m
    have t₀ : c (Φ x) ∈ (pullbackChart Φ c).target := (pullbackChart Φ c).map_source m₀
    have e1 : G.rep (K.ι (X s)) c (c (Φ x)) = G.chartOperator a c (c (Φ x)) (G.rep (K.ι s) c (c (Φ x))) := by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (hX s)]
      exact (((d3 n V G Z).2.1 c sc _ t).1 a).2.1 (K.ι s)
    have e2 : G.rep (K₀.ι (X₀ (e s))) (pullbackChart Φ c) (c (Φ x)) = G.chartOperator a₀ (pullbackChart Φ c) (c (Φ x)) (G.rep (K₀.ι (e s)) (pullbackChart Φ c) (c (Φ x))) := by
      rw [show K₀.ι (X₀ (e s)) = fun x => a₀ x (K₀.ι (e s) x) from funext (hCompatBase (e s))]
      exact (((d3 n V G Z₀).2.1 _ hc2 _ t₀).1 a₀).2.1 (K₀.ι (e s))
    have hRepEq : G.rep (K₀.ι (e (X s))) (pullbackChart Φ c) (c (Φ x)) = G.rep (K₀.ι (X₀ (e s))) (pullbackChart Φ c) (c (Φ x)) := by
      rw [he c sc (X s) _ t, e1, e2, he c sc s _ t, q]
    have hRepX := (((d2 n V G Z₀).1 (K₀.ι (e (X s))) x).2 _ hc2 m₀).1
    have hRepXZero := (((d2 n V G Z₀).1 (K₀.ι (X₀ (e s))) x).2 _ hc2 m₀).1
    have hGammaCongr := congrArg (G.Γ (fromChartDeriv (pullbackChart Φ c) (c (Φ x)))) hRepEq
    exact hRepX.trans (hGammaCongr.trans hRepXZero.symm))
  exact ContinuousLinearMap.ext fun u => (key (e' u)).trans (congrArg X₀ (r u))

end FrameModel

theorem operator_transport_of_homeomorphism : ExtendedLaws → DimensionInvariantUnderPullback := by
  intro H n V _ _ _ G Z K Z₀ K₀ Φ hGridZeros sc
  obtain ⟨logDetDefect, holomorphic⟩ := (H.seriesInput n Z₀ Z Φ).2 hGridZeros
  obtain ⟨df', -⟩ := (H.seriesInput n Z₀ Z Φ).1 logDetDefect
  obtain ⟨e, he, -⟩ := H.harmonicTransfer n V G Z K Z₀ K₀ Φ logDetDefect
  obtain ⟨e', hInvSpec, -⟩ := H.harmonicTransfer n V G Z₀ K₀ Z K Φ.symm df'
  have iso := (H.EstimateFacts n V G Z K Z₀ K₀ Φ logDetDefect e e' he hInvSpec).1
  have hTransfer := H.OperatorBounds n V G Z K Z₀ K₀ Φ logDetDefect e e' he hInvSpec sc
  obtain ⟨p, b', f'⟩ := (H.modelsExist n V G Z).2 K
  obtain ⟨p₀, hp0Mem, f₀'⟩ := (H.modelsExist n V G Z₀).2 K₀
  have hDOne : ∀ (Z : KahlerManifold n) (c : ComplexChart n Z.M), IsHolomorphicChart c → IsOrientedSmoothChart c := fun Z c h => ((H.D1 n Z).1 c h).1
  have hKProp : ∀ (Z : KahlerManifold n) (K : SectionHilbertModel G Z), K.IntertwinesPointwise K.P.N fun _ => G.N := fun Z K =>
    (H.PointwiseActionOperators n V G Z K).1 (fun _ => G.N) ((H.auxInput10 n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
  have cN : conjugateOp e e' K.P.N = K₀.P.N := FrameModel.conj_eq_of_local_agreement H.D2 H.auxInput10 he iso.right (hKProp Z K) (hKProp Z₀ K₀) fun x => by
    obtain ⟨c, hc, m⟩ : ∃ c : ComplexChart n Z.M, IsHolomorphicChart c ∧ Φ x ∈ c.source := ⟨_, Z.holomorphic (Φ x), mem_chart_source _ _⟩
    have m₀ : x ∈ (pullbackChart Φ c).source := ⟨trivial, m⟩
    have t₀ : c (Φ x) ∈ (pullbackChart Φ c).target := (pullbackChart Φ c).map_source m₀
    exact ⟨c, hDOne Z c hc, hDOne Z₀ _ (holomorphic c hc), m, ((H.auxInput10 n V G Z).2.2.1 c hc _ (c.map_source m)).2.2.1.trans
      ((H.auxInput10 n V G Z₀).2.2.1 _ (holomorphic c hc) _ t₀).2.2.1.symm⟩
  refine ⟨(H.FrameHeight K.S K.P K₀.S K₀.P e e' _ _ b' hp0Mem p p₀ iso f' f₀').1, fun r r₀ b b₀ f f₀ μ μ₀ h => ?_⟩
  obtain ⟨-, -, inv, -⟩ := H.FrameHeight K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀
  obtain ⟨-, c2, -, hCompat⟩ := H.frameHeightBounds K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀ cN
  obtain rfl : r = r₀ := (H.FrameHeight K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀).1
  have k : IsLocallyDbarExact μ := fun z => by
    obtain ⟨c, W, a, -⟩ := h (Φ.symm z)
    rw [Φ.apply_symm_apply] at a
    exact ⟨c, W, a⟩
  have k₀ : IsLocallyDbarExact μ₀ := fun x => by
    obtain ⟨c, W, -, a⟩ := h x
    exact ⟨_, W, a⟩
  obtain ⟨a1, -, a3, -⟩ := H.K1 n V G Z K μ k
  have hWeightedEq : conjugateOp e e' (K.endoAction μ) = K₀.endoAction μ₀ := FrameModel.conj_eq_of_local_agreement H.D2 H.auxInput10 he iso.right a1 (H.K1 n V G Z₀ K₀ μ₀ k₀).1 fun x => by
    obtain ⟨c, W, ⟨h1, h2, h3⟩, g1, g2, hEq⟩ := h x
    refine ⟨c, hDOne Z c h1, hDOne Z₀ _ g1, h2, ?_⟩
    have u0 : complexLinearPart3 (chartEndo μ₀ (pullbackChart Φ c) (c (Φ x))) = complexLinearPart3 (fderiv ℝ W (c (Φ x))) := hEq.self_of_nhds.2
    have u := h3.self_of_nhds.2.trans u0.symm
    have t₀ : c (Φ x) ∈ (pullbackChart Φ c).target := (pullbackChart Φ c).map_source g2
    rw [(((H.auxInput10 n V G Z).2.2.1 c h1 _ (c.map_source h2)).2.2.2.2.2.2.1 μ).1, (((H.auxInput10 n V G Z₀).2.2.1 _ g1 _ t₀).2.2.2.2.2.2.1 μ₀).1]
    unfold FormFiberModel.endoAction
    rw [u]
  have hInv := c2 _ a3
  rw [hCompat hTransfer] at inv hInv
  have q := FrameModel.trace_conj_unitary (selfOpMatrix b (K.endoAction μ)) inv
  rw [hInv, hWeightedEq] at q
  have v1 := ((H.M0 _).2 (selfOpMatrix b (K.endoAction μ)) (selfOpMatrix b (K.endoAction μ))).1
  have v2 := ((H.M0 _).2 (selfOpMatrix b₀ (K₀.endoAction μ₀)) (selfOpMatrix b₀ (K₀.endoAction μ₀))).1
  exact FrameModel.norm_eq_of_inner_self_eq (v1.trans (q.symm.trans v2.symm))

end ProjectiveVarieties2.OperatorModel
