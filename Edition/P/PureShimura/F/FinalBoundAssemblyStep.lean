/- Reading edition
Combines conjugation laws, eventual periodicity, adapted profiles, valuation bounds,
generic lifts, transition bounds and a unipotence criterion into one assembled implication
of the main framework.
-/

import P.PureShimura.C.ConeEquationsAndChartLifts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.S
open Matrix Complex Filter Topology MvPolynomial
open EntrywiseAnalyticAt (domainActionMatrix)
open EntrywiseAnalyticAt.P (E relMatrix chart_single_step_contraction chart2 integral_automorph_props arithmeticAction_mem_of_terms base_point_mem_domain)
variable {D : Datum2} (K : LocalAlgebraicChart D) {x y : Vec2 D.n ℝ} {f : ComplexFunction2 D} {k m r : ℕ} {S : Set (Vec2 D.n ℝ)} {s : ℂ}

theorem lam (it : ChartAnalyticityLaws) (hSum8 : ConjugationDataLaws) (hIdempotentExists : AlgebraicIdempotentExists) (hyPolar : AdaptedProfileScheme) (pf : ValuationLowerBound2) (logDetDefect : BoundedGenericLift2) (sp : ModelTransitionBounds) (un : PolyGrowthCongruentIsUnipotent) : existsGoodWronskianScalar := by
  intro D K k r θ bs σ θ' h
  obtain ⟨e, he, -⟩ := hIdempotentExists D
  have u : ∀ x d d', FieldInequalityAt K k θ θ' σ x d → FieldInequalityAt K k θ θ' σ x d' → K.lam d ^ k = K.lam d' ^ k := fun x d d' a b =>
    (un D K k r θ bs e d' d θ' he b.2.2 (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm) a.2.2).1
  have J := fun c => (hSum8 D K c).2.2.2.1
  refine fun x d x' d' a b => isPreconnected_connectedComponentIn.induction₂ (fun x x' => ∀ d d', FieldInequalityAt K k θ θ' σ x d →
    FieldInequalityAt K k θ θ' σ x' d' → K.lam d ^ k = K.lam d' ^ k) (fun x hx => ?_) (fun _ y _ _ v _ p q d d' a b =>
      let ⟨c, w⟩ := h y v; (p d c a w).trans (q c d' w b)) (fun _ _ _ _ p d d' a b => (p d' d b a).symm)
    (a.2.1 ▸ d.ok.2.1) (b.2.1 ▸ d'.ok.2.1) d d' a b
  obtain ⟨c, rfl, rfl, hcProp⟩ := h x hx
  obtain ⟨⟨𝒢, -, g1, g2⟩, -⟩ := hyPolar D K k r θ bs
  obtain ⟨⟨m, G⟩, hMemG, n⟩ := g2 _ c.ok.1
  choose G' hStep53 using fun a b => (logDetDefect D K _ _ _ c.ok.1 ((pf D K k r θ bs _ c.ok.1 m).2 G (g1 _ hMemG) a b)).1 c rfl
  have t := fun a b => (it D _).2.1 _ hx (J c _ _ _ (hStep53 a b)).2.1
  have n' : (of (G' · · c.y')).det ≠ 0 := fun z => (map_ne_zero c.σ).2 n (by
    rw [c.σ.map_det, show c.σ.mapMatrix (G c.y) = c.s ^ (k * m) • of (G' · · c.y') from
      Matrix.ext fun a b => (J c _ _ _ (hStep53 a b)).2.2.1, det_smul, z, mul_zero])
  have hDetCont : ContinuousWithinAt (fun x => (of (G' · · x)).det) D.X c.y' := (Continuous.matrix_det continuous_id).continuousAt
    |>.comp_continuousWithinAt (continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun b => (t a b).1)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (((Ab.tendsto_pt_nhdsWithin K.toThetaCoordinateChange hx).eventually ((hDetCont.tendsto.eventually_ne n').and
    (eventually_all.2 fun a => eventually_all.2 fun b => (t a b).2.1))).and (K.op.1.eventually_mem (K.bij.2 _ hx).1))
  have op : PolynomialAction D (K.pt '' Metric.ball (K.cd c.y') ε) := by
    rintro _ ⟨v, a, rfl⟩
    have b := K.bij.1 v (hε v a).2
    exact ⟨b.1, (Ab.eventually_nhdsWithin_iff_chart K.toThetaCoordinateChange b.1).2 (b.2.symm ▸ (Metric.isOpen_ball.eventually_mem a).mono fun w q => ⟨w, q, rfl⟩)⟩
  have m0 : c.y' ∈ K.pt '' Metric.ball (K.cd c.y') ε := ⟨_, Metric.mem_ball_self ε0, (K.bij.2 _ hx).2.1⟩
  refine Eventually.mono (op _ m0).2 fun x' v d d' a b => ?_
  obtain ⟨d'', hScaledNLe, -, hTagCapacity, hIndexCardLe, -, hCostLeSize⟩ := (sp D K k r θ bs c θ' m G (fun x => of (G' · · x)) _ (g1 _ hMemG) hcProp hStep53 op
    ((convex_ball _ _).isPreconnected.image _ (K.hAnalytic2.1.continuousOn.mono fun v a => (hε v a).2)) m0 (fun x v =>
      ⟨fun i => let ⟨d, w⟩ := h x (op x v).1; w.2.1 ▸ (J d _ _ _ (w.2.2 i)).2.1,
        let ⟨w, p, q⟩ := v; q ▸ (hε w p).1.2⟩) x' v).2 d'.y d'.ok.1 (let ⟨w, p, q⟩ := v; q ▸ (hε w p).1.1)
    ⟨d'.s ^ k, pow_ne_zero _ d'.ok.2.2.2.1, funext fun i => b.1 ▸ b.2.1 ▸ (J d' _ _ _ (b.2.2 i)).2.2.1⟩
  exact (u _ _ _ a ⟨rfl, rfl, hcProp⟩).trans (hCostLeSize.symm.trans (u _ _ _ ⟨hScaledNLe, hTagCapacity, hIndexCardLe⟩ b))

end PureShimura2.scaleFactor5.S
