/- Reading edition
Combines projective geometry inputs with an auxiliary closure hypothesis to show line
fields exist on the relevant family, using regularity when differences vanish.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
import P.Varieties.R.RationalChartFormTransformation
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
theorem line_field_existence_proof : ProjectiveGeometryInputs → DeterminantFormLaws2 → lineFieldExistence := by
  intro o t1 σ J J' G G' P Z ε hP pj g hGAux
  have cl := o.ConeTangentCriterion σ.N' J' G'
  have hConeTangent := o.ConeTangentCriterion σ.N J G
  have k := fun x (m : x ∈ vanishingLocus2 G') => hP.periodPoints2 ℂ (RingHom.id ℂ) x ((cl _).1.2 m)
  refine ⟨?_, fun e he => ?_⟩
  · choose x m hx using fun z : Z.M => pj.lines.2.le ⟨z, rfl⟩
    choose B hB using fun z => (k _ (m z)).1
    refine ⟨fun i z => projectorMatrix (g *ᵥ P.point2 (RingHom.id ℂ) (B z) (x z) i), fun x' m' β z i h0 e => ?_⟩
    obtain ⟨a, a0, e1⟩ := (((cl _).2.2.2.1 m'.1).2.2 _ (m z).1).1 (e.symm.trans (hx z).symm)
    have h1 := (chartTransform2.hom hP h0 a0).1
    have e2 : P.point2 (RingHom.id ℂ) β (a • x') i = P.point2 (RingHom.id ℂ) β x' i :=
      funext fun j => chartTransform2.eval_smul_homogeneous8 (((hP.hom β).2.2 i).2 j) (hP.hom β).1 a0 x'
    rw [← e1] at h1 e2
    obtain ⟨t, ht⟩ := (((k _ (m z)).2 β h1).2 _ (hB z)).1 i
    have t0 : t ≠ 0 := fun t0 => (((k _ (m z)).2 _ (hB z)).1 i).1 (by rw [ht, t0, zero_smul])
    dsimp only
    rw [ht, mulVec_smul, (hConeTangent _).2.2.1 t t0, e2]
  have key : ∀ (c : ComplexChart (σ.r * σ.n) Z.M) p x β i, IsHolomorphicChart c → IsRegularProjectiveLiftAt G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
      IsLocalAnalyticLift (e i) c (fun y => g *ᵥ P.point2 (RingHom.id ℂ) β (p y) i) x := fun c p x β i hc hp h0 => by
    refine ⟨hc, hp.1, ?_⟩
    filter_upwards [hp.2, (AnalyticAt.comp (g := fun z => eval z (P.h β)) (chartTransform2.analyticAt_eval6 _ _)
      hp.2.self_of_nhds.1.1).continuousAt.eventually_ne h0] with y u n1
    refine ⟨((LinearMap.toContinuousLinearMap g.mulVecLin).analyticAt _).comp
      (((t1 σ J J' G G' P Z ε hP pj).2.2 p y β u.1.1 n1).1 i), fun z => (((k _ u.2.1).2 β n1).1 i).1 ?_,
      (he _ u.2.1 β _ i n1 u.2.2.1.symm).symm⟩
    exact Matrix.eq_zero_of_mulVec_eq_zero hGAux z
  refine ⟨fun i x => ?_, key⟩
  obtain ⟨p, hp⟩ := (pj.holomorphic _).1 (Z.holomorphic x) x (mem_chart_source _ x)
  obtain ⟨β, h0⟩ := (k _ hp.2.self_of_nhds.2.1).1
  exact ⟨_, _, key _ p x β i (Z.holomorphic x) hp h0⟩

end ProjectiveVarieties2.OperatorModel
