/- Reading edition
Derives from the core manifold axioms the basic properties of top form sections, by
evaluating their local representations in holomorphic charts at points of each chart
target.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.C.ComplexSmoothnessAndNormHelpers

namespace ProjectiveVarieties2.OperatorModel
open Filter Topology Complex MeasureTheory
open scoped ContDiff

theorem top_form_section_properties_hold : ChartAnalysisLaws → TopFormSectionProperties := by
  intro C n V _ _ _ G Z K Ω hOmega
  have ev : ∀ c : ComplexChart n Z.M, IsHolomorphicChart c → ∀ y ∈ c.target, G.rep (fun x => Ω x • G.top) c =ᶠ[𝓝 y] fun z => chartDensity Ω c z • G.top :=
    fun c h y m => (c.open_target.eventually_mem m).mono fun z q => ((C.auxInput10 n V G Z).2.2.1 c h z q).2.2.2.2.2.2.2.2 Ω
  have hRepProp : IsLocallySmoothRep (G.rep fun x => Ω x • G.top) := (C.D2 n V G Z).2.1 _ fun x => by
    obtain ⟨c, h, m, a⟩ := hOmega x
    obtain ⟨O, hO, hOSub, hMemO⟩ := eventually_nhds_iff.1 a
    exact ⟨c, ((C.D1 n Z).1 c h).1, m, HolomorphicFrameSmoothness.contDiffAt_real_of_smul_holomorphic ((C.hEstimate14 _ _ _ O hOSub fun z q => (hO z q).differentiableWithinAt).contDiffAt (hOSub.mem_nhds hMemO))
      (ev c h _ (c.map_source m))⟩
  have op := C.PointwiseActionOperators n V G Z K
  have e1 : K.ι (K.top Ω) = fun x => Ω x • G.top := op.2.2.1 _ hRepProp
  have loc : ∀ x : Z.M, G.delOp (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 ∧
      G.zerothOrderOp (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 := fun x => by
    have h := ((C.HolomorphicChartDerivatives n Z _ _ x (Z.holomorphic x) (Z.holomorphic x) (mem_chart_source _ x) (mem_chart_source _ x)).2.2.1 Ω hOmega).self_of_nhds
    have e := ev _ (Z.holomorphic x) _ (mem_chart_target _ x)
    refine ⟨Finset.sum_eq_zero fun j _ => ?_, Finset.sum_eq_zero fun j _ => ?_⟩
    · rw [holomorphicPartial, HolomorphicFrameSmoothness.fderiv_real_eq_complex_smul h e, HolomorphicFrameSmoothness.fderiv_real_eq_complex_smul h e, smul_smul, ← sub_smul, smul_smul, map_smul, ((C.contractionIds n V G).2.2.2.2.2.2.2.2.2.2.1 j).1, smul_zero]
    · rw [antiholomorphicPartial, HolomorphicFrameSmoothness.fderiv_antiholomorphic_part_eq_zero h e, smul_zero, map_zero]
  have hChartSpec := fun x => (C.lefschetzTriple n V G _ (Z.pos x)).2.2.2.2.2.2.1
  refine ⟨e1, K.inj ?_, K.inj ?_, K.inj (funext fun x => ?_), HolomorphicFrameSmoothness.norm2 ((K.inner _ _).trans (integral_congr_ae (.of_forall fun x => ?_)))⟩
  · rw [K.d_eq, e1, map_zero]
    exact funext fun x => (congrArg₂ (· + ·) (loc x).1 (loc x).2).trans (add_zero _)
  · rw [map_zero]
    refine funext fun x => ((C.D2 n V G Z).1 _ x).1.symm.trans ((op.2.2.2.2.2.2.2.2 _ _ (Z.holomorphic x) _ (mem_chart_target _ x)).1.trans ?_)
    rw [e1]
    exact (loc x).2
  · refine (op.2.2.2.2.2.1 _ x).trans ?_
    rw [map_smul K.ι, e1]
    exact (map_smul _ _ _).trans ((congrArg (Ω x • ·) (hChartSpec x)).trans (smul_comm _ _ _))
  · obtain ⟨ρ, hρ⟩ := HolomorphicFrameSmoothness.exists_toEnd_algHom V
    have s := ((C.A1 _ n (G.T (Z.g x))).2.2.2 V ρ 0 G.top (Nat.zero_le _) (by rw [hρ, hChartSpec x]; simp [sl2Weight])).2
    rw [hρ, pow_zero, one_smul] at s
    have s' : G.σ (Z.g x) (Ω x • G.top) = Ω x • G.top := (map_smul _ _ _).trans (congrArg (Ω x • ·) s)
    rw [e1]
    exact (congrArg₂ (fun a b => G.q (Ω x • G.top) a / b) s' ((C.hGNonneg8 n).2.1 _ (Z.pos x)).2.1).trans (HolomorphicFrameSmoothness.sesq_smul_self_div G.q G.top_pairing_self_eq_one _ _)

end ProjectiveVarieties2.OperatorModel
