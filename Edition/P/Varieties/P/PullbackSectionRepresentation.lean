/- Reading edition
Combines bounded generators, pointwise transport facts and pullback form properties to
express coordinates of a pulled-back section as a product of operator matrices applied to
the coordinates of a weighted top form.
-/

import P.Varieties.P.PullbackFormDefinitions
import P.Varieties.A.AntilinearPartSmoothness
import P.Varieties.C.ChartTwistedSmoothness

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Matrix
open scoped ContDiff
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel

theorem pullback_section_representation_holds : ExtendedLaws → PointwiseTransportFacts → PullbackFormProperties → PullbackSectionRepresentation := by
  intro C op hLiftData4 n V _ _ _ G Z K X ψ F io r b fr l
  obtain ⟨it, li, -, hLiftData4⟩ := hLiftData4 n V G Z X ψ F io
  obtain ⟨-, op⟩ := op n V G
  obtain ⟨-, -, -, -, -, -, -, -, hThetaSpec⟩ := C.PointwiseActionOperators n V G Z K
  obtain ⟨-, t2, hThetaZ, -⟩ := C.auxInput10 n V G Z
  obtain ⟨-, hHalfPeriodX, hTranslateX, -⟩ := C.auxInput10 n V G X
  obtain ⟨r1, r2, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, hGComp, -, -, hGLast⟩ := C.G2 n V G
  obtain ⟨m1, -, hRhoInvMul⟩ := (C.filtrationModule K.S K.P ((C.modelsExist n V G Z).2 K).1 r b fr).2.2.2.2.2.2.2.2.2.1 K.P.halfDifferentialMinusCommutator (by simp)
  have contDiffAt_smul_pullback : ∀ {Y : KahlerManifold n} {c : ComplexChart n Y.M}, IsHolomorphicChart c → IsOrientedSmoothChart c := fun {Y _} h => ((C.D1 n Y).1 _ h).1
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : ComplexChart n Z.M, IsHolomorphicChart c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (contDiffAt_smul_pullback hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (contDiffAt_smul_pullback hc) hx).1.symm))
  have hSmooth : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (f : E n → B) y, IsHolomorphicNear f y → ContDiffAt ℂ ∞ f y := fun B _ _ _ f y h => by
    obtain ⟨O, p, o, m⟩ := eventually_nhds_iff.1 h
    exact (C.hEstimate14 _ B f O o fun z u => (p z u).differentiableWithinAt).contDiffAt (o.mem_nhds m)
  have hPairEval : ∀ {c c' z}, Pair ψ c c' z → chartLocalRep ψ c c' (c z) = c' (ψ z) := fun {c c' _} h => congrArg (fun x => c' (ψ x)) (c.left_inv h.2.2.1)
  have ev : ∀ {c c' z}, Pair ψ c c' z → ∀ᶠ y in 𝓝 (c z), chartLocalRep ψ c c' y ∈ c'.target ∧ ∀ (a : Z.M → V →L[ℂ] V) (A : X.M → V →L[ℂ] V), a (c.symm y) = A (ψ (c.symm y)) →
      G.rep (G.over ψ F a) c y = ((toMatrix5 (toP c' (chartLocalRep ψ c c' y))).det * F (c.symm y)) • G.Γ (fderiv ℝ (chartLocalRep ψ c c') y) (G.chartOperator A c' (chartLocalRep ψ c c' y) G.top) := fun {c c' z} h => by
    filter_upwards [c.open_target.mem_nhds (c.map_source h.2.2.1), ((io.1.tendsto z).comp (c.tendsto_symm h.2.2.1)).eventually (c'.open_source.mem_nhds h.2.2.2)] with y p q
    have q : ψ (c.symm y) ∈ c'.source := q
    refine ⟨c'.map_source q, fun a A e => ?_⟩
    have := (hLiftData4 c c' (c.symm y) ⟨h.1, h.2.1, c.map_target p, q⟩).2.2.1 a
    rw [c.right_inv p, e.trans (congrArg A (c'.left_inv q).symm)] at this
    exact this
  have pt : ∀ {c c' z}, Pair ψ c c' z → ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, IsLocallyDbarExact ν) → ContDiffAt ℝ ∞ (fun y => G.chartOperator (G.operatorWordProduct k) c' y G.top) (chartLocalRep ψ c c' (c z)) ∧
      G.zerothOrderOp (fun y => G.chartOperator (G.operatorWordProduct k) c' y G.top) (chartLocalRep ψ c c' (c z)) = 0 := fun {c c' z} h k p => by
    rw [hPairEval h]
    exact ((hLiftData4 c c' z h).2.2.2 k p).self_of_nhds
  have hOverExists : ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, IsLocallyDbarExact ν) → ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.operatorWordProduct k (ψ z)) ∧ K.P.halfDifferentialMinusCommutator s = 0 := fun k p => by
    obtain ⟨s, e⟩ := (K.range _).2 (r2 (G.over ψ F fun z => G.operatorWordProduct k (ψ z)) fun z => by
      obtain ⟨c, c', h, h1, h2⟩ := io.2 z
      exact ⟨c, contDiffAt_smul_pullback h.1, h.2.2.1, (SectionRepresentation.contDiffAt_smul_pullback hGComp ((hSmooth _ _ _ h1).restrict_scalars ℝ) ((hSmooth _ _ _ h2).restrict_scalars ℝ) (pt h k p).1).congr_of_eventuallyEq
        ((ev h).mono fun y q => q.2 _ (G.operatorWordProduct k) rfl)⟩)
    refine ⟨s, e, ext _ _ fun z => ?_⟩
    obtain ⟨c, c', h, h1, h2⟩ := io.2 z
    refine ⟨c, h.1, h.2.2.1, ?_⟩
    rw [(hThetaSpec c s h.1 _ (c.map_source h.2.2.1)).1, e, map_zero]
    exact ((Smooth3.reduce_congr_of_eventuallyEq G ((ev h).mono fun y q => q.2 _ (G.operatorWordProduct k) rfl)).trans (op _ 0 0 0 _ _ _ h1 h2 (pt h k p).1 (pt h k p).2).1).trans (map_zero _).symm
  induction l with
  | nil =>
    refine fun _ => ⟨_, (C.HolomorphicFrameSmoothness n V G Z K _ it).1.trans (funext fun z => ?_), (C.HolomorphicFrameSmoothness n V G Z K _ it).2.2.1, (one_mulVec _).symm⟩
    show _ = F z • G.Γ (chartDerivAt ψ z) G.top
    rw [(hGLast _ (li z)).1, smul_smul]
  | cons q l ih =>
    intro h
    obtain ⟨μ, ν⟩ := q
    obtain ⟨s, s1, s2, hsSpec⟩ := ih fun q m => h q (List.mem_cons_of_mem _ m)
    obtain ⟨s', hCurve, hAck⟩ := hOverExists (((μ, ν) :: l).map Prod.snd) (List.forall_mem_map.2 fun q m => (h q m).1)
    have p : ∀ ν ∈ l.map Prod.snd, IsLocallyDbarExact ν := List.forall_mem_map.2 fun q m => (h q (List.mem_cons_of_mem _ m)).1
    obtain ⟨-, w, hw⟩ : IsPullbackCompatiblePotential ψ μ ν := h (μ, ν) List.mem_cons_self
    obtain ⟨a1, -, a2, -⟩ := C.K1 n V G Z K μ fun z => by
      obtain ⟨c, -, W, -, u, -⟩ := hw z
      exact ⟨c, W, u⟩
    have key : ∀ z, ∃ c : ComplexChart n Z.M, IsHolomorphicChart c ∧ z ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep (G.over ψ F fun x => G.conjLinearPart (w x) * G.operatorWordProduct (l.map Prod.snd) (ψ x)) c) (c z) ∧
        G.zerothOrderOp (G.rep (G.over ψ F fun x => G.conjLinearPart (w x) * G.operatorWordProduct (l.map Prod.snd) (ψ x)) c) (c z) = G.rep (K.ι (K.endoAction μ s)) c (c z) - G.rep (K.ι s') c (c z) := fun z => by
      obtain ⟨c, c', W, W', u, u', v⟩ := hw z
      have o : Pair ψ c c' z := ⟨u.1, u'.1, u.2.1, u'.2.1⟩
      have d := u'.2.2.self_of_nhds
      rw [← hPairEval o] at d
      obtain ⟨opWitness, hOpSpec⟩ := (op _ W (fun y => fromChartDeriv c' (chartLocalRep ψ c c' y) (w (c.symm y))) W' _ _ _ (hLiftData4 c c' z o).1 (hLiftData4 c c' z o).2.1 (pt o _ p).1 (pt o _ p).2).2 u.2.2.self_of_nhds.1 d.1 v
      have e : G.rep (G.over ψ F fun x => G.conjLinearPart (w x) * G.operatorWordProduct (l.map Prod.snd) (ψ x)) c =ᶠ[𝓝 (c z)] fun y => ((toMatrix5 (toP c' (chartLocalRep ψ c c' y))).det * F (c.symm y)) •
          G.Γ (fderiv ℝ (chartLocalRep ψ c c') y) (G.conjLinearPart (fromChartDeriv c' (chartLocalRep ψ c c' y) (w (c.symm y))) (G.chartOperator (G.operatorWordProduct (l.map Prod.snd)) c' (chartLocalRep ψ c c' y) G.top)) := (ev o).mono fun y q => by
        rw [q.2 _ ((fun _ => G.conjLinearPart (w (c.symm y))) * G.operatorWordProduct (l.map Prod.snd)) rfl, ((hHalfPeriodX c' (contDiffAt_smul_pullback u'.1) _ q.1).1 _).2.2, (hTranslateX c' u'.1 _ q.1).2.2.2.2.2.2.2.1 fun _ => w (c.symm y)]
        rfl
      obtain ⟨hEvalLeft, hEvalRight⟩ := (ev o).self_of_nhds
      have m := c.map_source u.2.1
      refine ⟨c, u.1, u.2.1, opWitness.congr_of_eventuallyEq e, (Smooth3.reduce_congr_of_eventuallyEq G e).trans (hOpSpec.trans ?_)⟩
      rw [show K.ι (K.endoAction μ s) = fun x => G.endoAction (μ x) (K.ι s x) from funext (a1 s), ((t2 c (contDiffAt_smul_pullback u.1) _ m).1 fun x => G.endoAction (μ x)).2.1, ((hThetaZ c u.1 _ m).2.2.2.2.2.2.1 μ).1,
        (Smooth3.actions_congr_of_antilinearPart_eq G u.2.2.self_of_nhds.2).1, s1, hCurve, hEvalRight _ (G.operatorWordProduct (l.map Prod.snd)) rfl, hEvalRight _ ((fun x => G.endoAction (ν x)) * G.operatorWordProduct (l.map Prod.snd)) rfl,
        ((hHalfPeriodX c' (contDiffAt_smul_pullback u'.1) _ hEvalLeft).1 _).2.2, ((hTranslateX c' u'.1 _ hEvalLeft).2.2.2.2.2.2.1 ν).1, (Smooth3.actions_congr_of_antilinearPart_eq G d.2).1]
      rfl
    obtain ⟨t, t1⟩ := (K.range _).2 (r2 _ fun z => (key z).imp fun c u => ⟨contDiffAt_smul_pullback u.1, u.2.1, u.2.2.1⟩)
    have e : K.P.halfDifferentialMinusCommutator t = K.endoAction μ s - s' := ext _ _ fun z => (key z).imp fun c u => ⟨u.1, u.2.1, by
      rw [(hThetaSpec c t u.1 _ (c.map_source u.2.1)).1, t1, u.2.2.2, map_sub]
      exact (map_sub _ _ _).symm⟩
    refine ⟨s', hCurve, hAck, ?_⟩
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ← hsSpec, ← hRhoInvMul _ s a2 s2]
    refine funext fun i => ?_
    have := congrFun (m1 t) i
    rw [e, Completion.coe_sub, co, inner_sub_right] at this
    exact (sub_eq_zero.1 this).symm

end ProjectiveVarieties2.OperatorModel
