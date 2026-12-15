/- Reading edition
Combines the projective geometry inputs with analyticity of the defining polynomial family
to show that local top forms in a moving family are represented by smooth functions on
open neighborhoods.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
import P.Varieties.F.FubiniStudyCurveDerivatives

set_option autoImplicit false

noncomputable section

open Filter Topology MvPolynomial SmoothHypersurfaces2
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel

theorem smooth_local_top_form_of_analyticity : ProjectiveGeometryInputs → analyticityHypothesis → smoothLocalTopForm := by
  intro o pa σ J J' _ _ D hD p U G G' P hc s O Φ A c₀ c φ Q hO hm q hq
  have hSndMem : ∀ q ∈ A, q.2 ∈ O := fun q hq => (hm.sub hq).2
  have aQ : ∀ q ∈ A, AnalyticAt ℂ Q (φ q, q.2) := fun q hq => (hm.eq ⟨q.2, hSndMem q hq⟩ q.1 hq).2.2.2.1
  have hQMem : Q (φ q, q.2) ∈ vanishingLocus2 (G' q.2) := (hm.eq ⟨q.2, hSndMem q hq⟩ q.1 hq).2.2.2.2.1.self_of_nhds
  obtain ⟨β, hβ⟩ := ((hc.patch q.2 (hO (hSndMem q hq))).periodPoints2 ℂ (RingHom.id ℂ) _ ((o.ConeTangentCriterion _ _ (G' q.2) _).1.2 hQMem)).1
  have hSmoothAt : ∀ q ∈ A, ContDiffAt ℝ ∞ (fun q : E (σ.r * σ.n) × E p => (φ q, q.2)) q := fun q hq =>
    (hm.smooth.contDiffAt (hm.isOpen.mem_nhds hq)).prodMk contDiffAt_snd
  have hAnalyticPair : ∀ q ∈ A, AnalyticAt ℂ (fun z : E (σ.r * σ.n) × E p => (Q z, z.2)) (φ q, q.2) := fun q hq =>
    (aQ q hq).prod analyticAt_snd
  have hAnalyticEval : ∀ q ∈ A, AnalyticAt ℂ (fun z : E (σ.r * σ.n) × E p => eval (Q z) ((P z.2).h β)) (φ q, q.2) := fun q hq =>
    AnalyticAt.comp (f := fun z : E (σ.r * σ.n) × E p => (Q z, z.2)) (x := (φ q, q.2))
      (pa σ J J' p U G G' P hc q.2 (hO (hSndMem q hq)) (Q (φ q, q.2)) β).1 (hAnalyticPair q hq)
  have ch : ContinuousOn (fun q : E (σ.r * σ.n) × E p => eval (Q (φ q, q.2)) ((P q.2).h β)) A := fun q hq =>
    (ContinuousAt.comp (f := fun q : E (σ.r * σ.n) × E p => (φ q, q.2)) (x := q) (hAnalyticEval q hq).continuousAt
      (hSmoothAt q hq).continuousAt).continuousWithinAt
  let W : E (σ.r * σ.n) × E p → Fin σ.r × Fin σ.n → E σ.N' := fun z a => fderiv ℂ Q z (Pi.single (finProdFinEquiv a) 1, 0)
  let H : E (σ.r * σ.n) × E p → ℂ := fun z => (P z.2).liftValue (RingHom.id ℂ) β (Q z) (W z)
  have hAnalyticW : ∀ q ∈ A, AnalyticAt ℂ W (φ q, q.2) := fun q hq => AnalyticAt.pi fun a =>
    ((ContinuousLinearMap.apply ℂ (E σ.N') ((Pi.single (finProdFinEquiv a) 1, 0) : E (σ.r * σ.n) × E p)).analyticAt _).comp
      (aQ q hq).fderiv
  have aH : ∀ q ∈ A, eval (Q (φ q, q.2)) ((P q.2).h β) ≠ 0 → AnalyticAt ℂ H (φ q, q.2) := fun q hq h0 =>
    AnalyticAt.comp (f := fun z : E (σ.r * σ.n) × E p => ((Q z, z.2), W z)) (x := (φ q, q.2))
      (((pa σ J J' p U G G' P hc q.2 (hO (hSndMem q hq)) (Q (φ q, q.2)) β).2.2 h0).2 (W (φ q, q.2))) ((hAnalyticPair q hq).prod (hAnalyticW q hq))
  refine ⟨A ∩ (fun q : E (σ.r * σ.n) × E p => eval (Q (φ q, q.2)) ((P q.2).h β)) ⁻¹' {0}ᶜ,
    ch.isOpen_inter_preimage hm.isOpen isOpen_compl_singleton, ⟨hq, hβ⟩, Set.inter_subset_left,
    fun q => H (φ q, q.2), fun q hq => ?_, fun q hq => ?_, fun t y hy => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ H (φ q, q.2) := ((aH q hq.1 hq.2).contDiffAt (n := ∞)).restrict_scalars ℝ
    exact (ContDiffAt.comp (f := fun q : E (σ.r * σ.n) × E p => (φ q, q.2)) q h1 (hSmoothAt q hq.1)).contDiffWithinAt
  · exact DifferentiableAt.comp (f := fun t : E p => (φ (q.1, t), t)) q.2 (aH q hq.1 hq.2).differentiableAt
      ((hm.holo q hq.1).prodMk differentiableAt_id)
  · obtain ⟨e1, e2, -, hE, -⟩ := hm.eq t y hy.1
    have top := ((hD (G' t) (o.holomorphicCharts _ _ _ _ _ _ J' U G' hc.top t (hO t.2))).2.2 (G t) (P t) (hc.patch t (hO t.2))).1.2
    have k : ∀ z, c t (Φ t (c₀.symm y)) = z → eval (Q (z, t)) ((P t).h β) ≠ 0 → chartDensity (D.Ω (G' t) (P t)) (c t) z =
        (P t).liftValue (RingHom.id ℂ) β (Q (z, t)) (pairPartialDeriv (fun y' => Q (y', t)) z) := by
      rintro _ rfl h0
      exact top (c t) (fun y' => Q (y', t)) _ β (hm.holomorphic t) e2 h0
    refine (k _ e1 hy.2).trans ?_
    have hCompEq : pairPartialDeriv (fun y' => Q (y', t)) (φ (y, t)) = W (φ (y, t), t) := funext fun a => canonicalClass.fderiv_partial_left hE _
    rw [hCompEq]

end ProjectiveVarieties2.OperatorModel
