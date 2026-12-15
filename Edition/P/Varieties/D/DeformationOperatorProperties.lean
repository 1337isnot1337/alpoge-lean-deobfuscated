/- Reading edition
Derives the stated properties of the deformation operator on locally ∂̄ exact forms from
the bundled prime selection hypotheses and their model component.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.A.AntilinearPartSmoothness

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
namespace ProjectiveVarieties2.OperatorModel

theorem deformationOperatorProperties_of_laws : ChartAnalysisLaws → deformationOperatorProperties := by
  intro C n V _ _ _ G Z K μ hμ
  obtain ⟨hCommute, -, -, -, -, -, -, hOpSpec, hOpRest⟩ := C.PointwiseActionOperators n V G Z K
  obtain ⟨t1, t2, hTSpec, hMemList, -⟩ := C.auxInput10 n V G Z
  obtain ⟨r1, -, hRSpec, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hComp⟩ := C.contractionIds n V G
  have hD1 : ∀ {c : ComplexChart n Z.M}, IsHolomorphicChart c → IsOrientedSmoothChart c := fun h => ((C.D1 n Z).1 _ h).1
  have tg : ∀ {c : ComplexChart n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} h => c.open_target.mem_nhds (c.map_source h)
  have ev : ∀ {c W x}, IsLocalRepresentative μ c W x → ∀ᶠ y in 𝓝 (c x), G.chartOperator (fun x => G.endoAction (μ x)) c y = G.endoAction (fderiv ℝ W y) ∧ G.chartOperator (fun x => G.beltramiBarAction (μ x)) c y = G.beltramiBarAction (fderiv ℝ W y) :=
    fun {c _ _} h => ((tg h.2.1).and h.2.2).mono fun y q => ⟨((hTSpec c h.1 y q.1).2.2.2.2.2.2.1 μ).1.trans (Smooth3.actions_congr_of_antilinearPart_eq G q.2.2).1,
      ((hTSpec c h.1 y q.1).2.2.2.2.2.2.1 μ).2.trans (Smooth3.actions_congr_of_antilinearPart_eq G q.2.2).2⟩
  have a1 : ∀ s x, K.ι (K.endoAction μ s) x = G.endoAction (μ x) (K.ι s x) := hCommute _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, hD1 h.1, h.2.1, ((Smooth3.contDiff_antilinearAction G).contDiffAt.comp _ (Smooth3.fderiv_regular_of_contDiffAt h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.1)⟩)
  have a2 : ∀ s x, K.ι (K.beltramiBarAction μ s) x = G.beltramiBarAction (μ x) (K.ι s x) := hCommute _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, hD1 h.1, h.2.1, ((Smooth3.contDiff_beltramiBarAction G).contDiffAt.comp _ (Smooth3.fderiv_regular_of_contDiffAt h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.2)⟩)
  have hIotaComm : ∀ s x, K.ι (K.P.N s) x = G.N (K.ι s x) := hCommute _ (hMemList _ List.mem_cons_self)
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : ComplexChart n Z.M, IsHolomorphicChart c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (hD1 hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (hD1 hc) hx).1.symm))
  have act : ∀ {X : K.S →L[ℂ] K.S} {a : Z.M → V →L[ℂ] V}, (∀ s x, K.ι (X s) x = a x (K.ι s x)) → ∀ s (c : ComplexChart n Z.M), IsHolomorphicChart c → ∀ y ∈ c.target,
      G.rep (K.ι (X s)) c y = G.chartOperator a c y (G.rep (K.ι s) c y) := fun {X a} h s c hc y hy => by
    rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
    exact ((t2 c (hD1 hc) y hy).1 a).2.1 _
  have e1 := fun s (c : ComplexChart n Z.M) (hc : IsHolomorphicChart c) y (hy : y ∈ c.target) =>
    (C.delBarIds n V G _ y ((hRSpec _ ((K.range _).1 ⟨s, rfl⟩)).2 c (hD1 hc) y hy).1).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨a1, a2, LinearMap.ext fun s => ext _ _ fun x => ?_, ContinuousLinearMap.ext fun s => K.inj (funext fun x => ?_), fun u v => ?_, ?_⟩
  · obtain ⟨c, W, h⟩ := hμ x
    have m := c.map_source h.2.1
    refine ⟨c, h.1, h.2.1, ?_⟩
    show G.rep (K.ι (K.endoAction μ (K.P.halfDifferentialMinusCommutator s))) c (c x) = G.rep (K.ι (K.P.halfDifferentialMinusCommutator (K.endoAction μ s))) c (c x)
    rw [act (a := fun x => G.endoAction (μ x)) a1 _ c h.1 _ m, (hOpRest c _ h.1 _ m).1, (hOpRest c _ h.1 _ m).1, (ev h).self_of_nhds.1, ← (e1 s c h.1 _ m W h.2.2.self_of_nhds.1).2]
    exact Smooth3.reduce_congr_of_eventuallyEq G (((tg h.2.1).and (ev h)).mono fun y q => by rw [act (a := fun x => G.endoAction (μ x)) a1 s c h.1 y q.1, q.2.1])
  · show K.ι (K.P.N (K.endoAction μ s) - K.endoAction μ (K.P.N s)) x = K.ι ((-2 : ℂ) • K.endoAction μ s) x
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hIotaComm, a1, a1, hIotaComm]
    exact DFunLike.congr_fun (hComp (μ x)).1 (K.ι s x)
  · rw [hOpSpec, hOpSpec]
    exact congrArg (integral K.μ) (funext fun x => by rw [a1, a2, (hComp (μ x)).2.1 _ _])
  rintro ⟨w, hw⟩
  have conjLinearPart := fun (c : ComplexChart n Z.M) (hc : IsHolomorphicChart c) y (hy : y ∈ c.target) => (hTSpec c hc y hy).2.2.2.2.2.2.2.1 w
  have a3 : ∀ s x, K.ι (K.liftOperator (fun x => G.conjLinearPart (w x)) s) x = G.conjLinearPart (w x) (K.ι s x) := hCommute _ (t1 _ fun x => by
    obtain ⟨c, h⟩ := hw x
    exact ⟨c, hD1 h.1, h.2.1, ((Smooth3.contDiff_linearContraction G).contDiffAt.comp _ h.2.2.self_of_nhds.1).congr_of_eventuallyEq ((tg h.2.1).mono (conjLinearPart c h.1))⟩)
  refine ⟨K.liftOperator fun x => G.conjLinearPart (w x), LinearMap.ext fun s => ext _ _ fun x => ?_⟩
  generalize K.liftOperator (fun x => G.conjLinearPart (w x)) = Y at a3 ⊢
  obtain ⟨c, h⟩ := hw x
  have m := c.map_source h.2.1
  refine ⟨c, h.1, h.2.1, ?_⟩
  show G.rep (K.ι (K.endoAction μ s)) c (c x) = G.rep (K.ι (K.P.halfDifferentialMinusCommutator (Y s) + Y (K.P.halfDifferentialMinusCommutator s))) c (c x)
  have ad : ∀ u v : Z.M → V, G.rep (u + v) c (c x) = G.rep u c (c x) + G.rep v c (c x) := fun u v => map_add _ _ _
  rw [map_add, ad, act (a := fun x => G.endoAction (μ x)) a1 _ c h.1 _ m, act (a := fun x => G.conjLinearPart (w x)) a3 _ c h.1 _ m, (hOpRest c _ h.1 _ m).1, (hOpRest c _ h.1 _ m).1, (ev h).self_of_nhds.1,
    conjLinearPart c h.1 _ m, ← (e1 s c h.1 _ m _ h.2.2.self_of_nhds.1).1]
  exact congrArg (· + _) (Smooth3.reduce_congr_of_eventuallyEq G ((tg h.2.1).mono fun y q => by rw [act (a := fun x => G.conjLinearPart (w x)) a3 s c h.1 y q, conjLinearPart c h.1 y q]))
end ProjectiveVarieties2.OperatorModel
