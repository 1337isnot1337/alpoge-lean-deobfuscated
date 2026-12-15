/- Reading edition
Combines geometry inputs, smooth local top forms and nondegeneracy of nearby line fields
to produce, around each parameter, a neighborhood with homeomorphisms trivializing the
family and its forms.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
set_option autoImplicit false

noncomputable section
open Filter Topology
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel

theorem local_trivialization_exists_proof : ProjectiveGeometryInputs → smoothLocalTopForm → lineFieldsNondegenerateNearby → localTrivializationExists := by
  intro o tm nm σ J J' _ _ D hD p U G G' P hc s hs
  have pj : ∀ t ∈ U, IsProjectiveEmbedding σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht =>
    (hD (G' t) (o.holomorphicCharts _ _ _ _ 0 0 J' U G' hc.top t ht)).1
  obtain ⟨O, hOAffine, hO, hLocalSpec, Φ, hTranscGen, mv⟩ := o.upperPart _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s hs
  obtain ⟨μ', h1, h2, h3⟩ := o.instMap _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s O Φ hO hOAffine hLocalSpec mv
  refine ⟨O, hOAffine, hLocalSpec, Φ, μ', ⟨hO, fun x t ht => ?_, h2, ?_⟩, h3,
    nm σ J J' D hD p U G G' P hc s O hOAffine Φ hLocalSpec hTranscGen fun x => mv x s hOAffine⟩
  · obtain ⟨A, c₀, c, φ, Q, m, x0, xA⟩ := mv x t ht
    obtain ⟨A', hAPrime, hAPrimeSpec3, sub, hF⟩ := tm σ J J' D hD p U G G' P hc s O Φ A c₀ c φ Q hLocalSpec m _ xA
    have l := h1 A' c₀ c φ Q ⟨hAPrime, sub.trans m.sub, m.baseHolomorphic, m.holomorphic, m.smooth.mono sub, fun q a => m.holo q (sub a),
      fun q a => m.det q (sub a), fun t y a => m.eq t y (sub a)⟩
    refine ⟨A', c₀, c, φ, ⟨l.isOpen, l.sub, l.baseHolomorphic, l.holomorphic, l.smooth, l.holo, l.det, l.eq, l.metric, l.isVector_sum_elim, ?_⟩, x0, hAPrimeSpec3⟩
    rintro _ rfl
    exact hF
  · rintro _ rfl t ht
    exact ((hD (G' t) (o.holomorphicCharts _ _ _ _ 0 0 J' U G' hc.top t (hLocalSpec ht))).2.2 (G t) (P t) (hc.patch t (hLocalSpec ht))).1.1

end ProjectiveVarieties2.OperatorModel
