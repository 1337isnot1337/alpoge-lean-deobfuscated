/- Reading edition
Combines the core axioms with skew-adjointness of the differential operator to verify that
the constructed operator model satisfies its required axioms, including ordering and local
formula properties.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.M.ModelOperatorLocalRealization

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

theorem model_satisfies_axioms_of_skew_adjoint : ChartAnalysisLaws → differentialSkewAdjoint → modelSatisfiesAxioms := by
  intro C St n V _ _ _ G Z K
  obtain ⟨hOneLe, -, -, -, -, hActionBound, hActionEq, -⟩ := C.PointwiseActionOperators n V G Z K
  obtain ⟨-, t2, hThetaLevel, hThetaMem, -⟩ := C.auxInput10 n V G Z
  obtain ⟨r1, -, hDTwo, -⟩ := C.D2 n V G Z
  have hN : K.IntertwinesPointwise K.P.N fun _ => G.N := hOneLe _ (hThetaMem _ (by simp))
  have hh : K.IntertwinesPointwise K.P.h fun _ => G.h := hOneLe _ (hThetaMem _ (by simp))
  have hL : K.IntertwinesPointwise K.P.L fun x => G.L (Z.g x) := hOneLe _ (hThetaMem _ (by simp))
  have hΛ : K.IntertwinesPointwise K.P.Λ fun x => G.Λ (Z.g x) := hOneLe _ (hThetaMem _ (by simp))
  refine OperatorRealizationLemmas.hodgeAxioms_of_compatible C.contractionIds C.lefschetzTriple C.hodgeSign C.delBarIds hN hh hL hΛ
    (OperatorRealizationLemmas.eq_of_compatible_action (hActionEq _ _ _ hActionBound) OperatorRealizationLemmas.compatible_zero3 fun x => (C.hodgeSign n V G _ (Z.pos x)).1) (St n V G Z K) fun x => ?_
  obtain ⟨c, θ, hc, hx, hp⟩ := Z.distancePotential x
  have hs := ((C.D1 n Z).1 c hc).1
  refine ⟨c, fun s s' e => ?_, ?_, fun f hf => ((((C.E8 n V G).1 _ θ _ hp).self_of_nhds).2 f hf).2⟩
  · exact ((r1 (K.ι s) x).2 c hs hx).1.trans ((congrArg _ e).trans ((r1 (K.ι s') x).2 c hs hx).1.symm)
  · filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy s
    have a1 := (hDTwo _ ((K.range _).1 ⟨s, rfl⟩)).2 c hs y hy
    have a2 : ∀ X a, K.IntertwinesPointwise X a → G.rep (K.ι (X s)) c y = G.chartOperator a c y (G.rep (K.ι s) c y) := fun X a h => by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
      exact ((t2 c hs y hy).1 a).2.1 _
    refine ⟨a1.1, by rw [K.d_eq]; exact a1.2, ?_, ?_, ?_⟩
    · rw [a2 _ _ hN, (hThetaLevel c hc y hy).2.2.1]
    · rw [a2 _ _ hh, (t2 c hs y hy).2.2.1]
    · rw [a2 _ _ hL, (hThetaLevel c hc y hy).2.2.2.1]

end ProjectiveVarieties2.OperatorModel
