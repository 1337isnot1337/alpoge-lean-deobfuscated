/- Reading edition
Combines projective geometry inputs with an analyticity hypothesis to prove that each cone
is covered by countably many measurable pieces with injective scaled parametrizations.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
import P.Varieties.P.ProjectiveConeMeasurableCover

open MvPolynomial

namespace ProjectiveVarieties2.OperatorModel

theorem cone_cover_of_analyticity : ProjectiveGeometryInputs → analyticityHypothesis → MeasurableConeParametrization := fun o pa σ J J' _ p U G G' P hRepr ⟨b⟩ => by
  have pa := pa σ J J' p U G G' P hRepr
  obtain ⟨d, A, h1, h2⟩ := chartVolume.projective_local_parametrization_cover (n := σ.r * σ.n) G' U (fun β q => eval q.1 ((P q.2).h β)) b (fun β x t ht => (pa t ht x β).1.continuousAt)
    (fun β x t ht a ha h => (((pa t ht x β).2.1 a ha).1).trans_ne (mul_ne_zero (pow_ne_zero _ ha) h))
    (fun t ht x hx a ha => (((o.ConeTangentCriterion _ _ (G' t) x).2.2.2.2 _ (hRepr.top.form t ht) hx).2 a ha).1) fun t ht x hx => by
      obtain ⟨Ω, D, O, l, L, Q, g, a, b, c, e⟩ := o.modelExists2 _ _ _ _ _ _ J' U G' hRepr.top t ht x hx
      obtain ⟨β, hβ⟩ := ((hRepr.patch t ht).periodPoints2 ℂ (RingHom.id ℂ) x ((o.ConeTangentCriterion _ _ (G' t) x).1.2 hx)).1
      exact ⟨⟨Ω, D, O, l, L, Q, β, g, c⟩, a, b, e, hβ⟩
  exact ⟨fun i => (d i).Q, fun i => (d i).β, A, fun i => ⟨(h1 i).1, ⟨_, _, _, _, _, (d i).hasSl2Weights_sumNumberOp, (d i).sub, (h1 i).2.1⟩, (h1 i).2.2⟩, h2⟩

end ProjectiveVarieties2.OperatorModel
