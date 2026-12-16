/- Reading edition
Shows a vanishing finite product of analytic functions forces one factor to vanish
locally, relates neighborhoods in open subsets to the domain, and proves the conjugation
relation is closed under products and sums.
-/

import P.PureShimura.G.GaloisDatumUniqueness
import P.PureShimura.G.GermSpaceAnalyticContinuation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.Ab
open Matrix Complex Filter Topology PureShimura2.EntrywiseAnalyticAt.P
open MvPolynomial (eval isHomogeneous_one isHomogeneous_zero)
open EntrywiseAnalyticAt (domainActionMatrix)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)
variable {D : Datum2} (K : LocalAlgebraicChart D) (hBlockEnd : ConjugationDataLaws) {d : HasBoundedDuplicationModel D} {ι : Type}

theorem exists_factor_eventually_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ι → E → ℂ} {v : E} (a : ∀ i, AnalyticAt ℂ (F i) v)
    (s : Finset ι) (h : ∀ᶠ w in 𝓝 v, ∏ i ∈ s, F i w = 0) : ∃ i, F i =ᶠ[𝓝 v] 0 := by
  induction s using Finset.cons_induction with
  | empty => exact (one_ne_zero h.self_of_nhds).elim
  | cons i s m ih =>
    simp only [Finset.prod_cons] at h
    exact (hermitianDomain2 (a i) (Finset.analyticAt_fun_prod s fun i _ => a i) h).elim (⟨i, ·⟩) ih
theorem width3 {S : Set (Vec2 D.n ℝ)} (o : PolynomialAction D S) {x : Vec2 D.n ℝ} (h : x ∈ S) : 𝓝[S] x = 𝓝[D.X] x :=
  le_antisymm (nhdsWithin_mono _ fun z e => (o z e).1) (nhdsWithin_le_of_mem (o x h).2)
theorem locallyPathConnected_open (c : FunctionalTranscendence.ThetaCoordinateChange D) {S : Set (Vec2 D.n ℝ)} (o : PolynomialAction D S) : LocallyPathConnectedSpace S :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap (f := fun x : S => c.cd x) (c.hAnalytic2.2.mono fun z e => (o z e).1).restrict
    (fun x z e => Subtype.ext ((c.bij.2 _ (o x x.2).1).2.1.symm.trans ((congrArg c.pt e).trans (c.bij.2 _ (o z z.2).1).2.1)))
    (.of_nhds_le fun x W m => (((eventually_nhdsWithin_iff_chart c (o x x.2).1).1 (width3 o x.2 ▸ (eventually_nhdsWithin_iff_subtype x (p := fun z => c.cd z ∈ W)).2 m)).and
      (c.op.1.eventually_mem (c.bij.2 _ (o x x.2).1).1)).mono fun v e => (c.bij.1 v e.2).2 ▸ e.1)).locallyPathConnectedSpace

include hBlockEnd
theorem j_prod {k : ι → ℕ} {f f' : ι → ComplexFunction2 D} (h : ∀ i, K.J d (k i) (f i) (f' i)) (s : Finset ι) :
    K.J d (∑ i ∈ s, k i) (fun y => ∏ i ∈ s, f i y) fun y => ∏ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_one, mul_zero, Finset.sum_empty, Finset.prod_empty] using
      (hBlockEnd D K d).2.2.2.2.1 Empty 0 0 0 0 1 (fun i => i.elim) (isHomogeneous_one _ _)
  | cons i s m ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    exact (((hBlockEnd D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).1
theorem j_sum {k : ℕ} {f f' : ι → ComplexFunction2 D} (h : ∀ i, K.J d k (f i) (f' i)) (s : Finset ι) :
    K.J d k (fun y => ∑ i ∈ s, f i y) fun y => ∑ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_zero, one_mul, Finset.sum_empty] using
      (hBlockEnd D K d).2.2.2.2.1 Empty 1 k 0 0 0 (fun i => i.elim) (isHomogeneous_zero _ _ _)
  | cons i s m ih =>
    have := (((hBlockEnd D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).2 rfl
    rw [map_one, one_smul, one_smul] at this
    simp only [Finset.sum_cons]
    exact this

omit hBlockEnd in
theorem weightLevelSet (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hCoreInput7 : EntrywiseAnalyticAt.automorphicFormsClosure) [Fintype ι] {k : ι → ℕ} {f : ι → ComplexFunction2 D} (h : ∀ i, TaggedMatrixRank D (k i) (f i)) :
    ∃ (B : Type) (_ : Fintype B) (ρ : B → IntGL D.n), (∀ b, ρ b ∈ D.level2 3 ∧ ∀ i, TaggedMatrixRank D (k i) (EntrywiseAnalyticAt.certificateBoxes D (ρ b) (k i) (f i))) ∧
      (∀ γ ∈ D.level2 3, ∃ b, ∀ i, ∀ y ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D γ (k i) (f i) y = EntrywiseAnalyticAt.certificateBoxes D (ρ b) (k i) (f i) y) ∧
      (∀ b b', (∀ i, ∀ y ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D (ρ b) (k i) (f i) y = EntrywiseAnalyticAt.certificateBoxes D (ρ b') (k i) (f i) y) → b = b') ∧
      ∀ w : B ⊕ B → ι, D.IsAutomorphicForm 3 (∑ t, k (w t)) fun y => ∑ b, ∏ t, EntrywiseAnalyticAt.certificateBoxes D (ρ b) (k (w t)) (f (w t)) y := by
  let Ψ := fun γ i (y : D.X) => EntrywiseAnalyticAt.certificateBoxes D γ (k i) (f i) y
  have hImageFinite : (Ψ '' D.level2 3).Finite := (Set.Finite.pi' fun i => (h i).2).subset (by rintro _ ⟨γ, a, rfl⟩ i; exact ⟨γ, a, rfl⟩)
  have := hImageFinite.fintype
  choose ρ basePoint19 hReprEq using fun b : Ψ '' D.level2 3 => b.2
  have hCoordProp := fun b i => ((hCoreInput7 D).2.2 _ (k i) _ (isAut_of_mem_congruence (basePoint19 b))).1 (h i).1
  have c1 : ∀ γ ∈ D.level2 3, ∃ b, ∀ i, ∀ y ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D γ (k i) (f i) y = EntrywiseAnalyticAt.certificateBoxes D (ρ b) (k i) (f i) y := fun γ a =>
    ⟨⟨_, γ, a, rfl⟩, fun i y hy => (congrFun (congrFun (hReprEq ⟨_, γ, a, rfl⟩) i) ⟨y, hy⟩).symm⟩
  have c2 : ∀ b b', (∀ i, ∀ y ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D (ρ b) (k i) (f i) y = EntrywiseAnalyticAt.certificateBoxes D (ρ b') (k i) (f i) y) → b = b' := fun b b' e =>
    Subtype.ext ((hReprEq b).symm.trans ((funext fun i => funext fun y : D.X => e i y y.2).trans (hReprEq b')))
  refine ⟨_, this, ρ, fun b => ⟨basePoint19 b, fun i => ⟨hCoordProp b i, (h i).2.subset ?_⟩⟩, c1, c2, fun w => ⟨adjustedPlaceLogSum _ fun b =>
    Finset.prod_fn Finset.univ (fun t => EntrywiseAnalyticAt.certificateBoxes D (ρ b) (k (w t)) (f (w t))) ▸ (relMatrix D).prod_mem fun t _ => hCoordProp b _,
      fun δ a y hy => ?_⟩⟩
  · rintro _ ⟨γ, a, rfl⟩
    exact ⟨_, mul_mem (basePoint19 b) a, funext fun y : D.X => (certificateBoxes_comp cn a y.2).symm⟩
  choose π hπ using fun b => c1 _ (mul_mem (basePoint19 b) a)
  have e : ∀ b i, ∀ y ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D (ρ b) (k i) (f i) (act2 δ y) = D.idx5 (domainActionMatrix D δ) y ^ k i * EntrywiseAnalyticAt.certificateBoxes D (ρ (π b)) (k i) (f i) y :=
    fun b i y hy => by
      rw [← hπ b i y hy, ← certificateBoxes_comp cn a hy]
      exact (mul_div_cancel₀ _ (pow_ne_zero _ (finite_coord_valuations_below_one cn (isAut_of_mem_congruence a) hy).1)).symm
  have hPiBij : Function.Bijective π := Finite.injective_iff_bijective.1 fun b b' p => c2 b b' fun i y hy => by
    have m := arithmeticAction_mem_of_terms (isAut_of_mem_congruence (inv_mem a)) hy
    rw [← arithmeticAction_inv_apply δ⁻¹ y, inv_inv, e b i _ m, e b' i _ m, p]
  simp only [e _ _ y hy, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  exact congrArg _ (hPiBij.sum_comp fun b => ∏ t, EntrywiseAnalyticAt.certificateBoxes D (ρ b) (k (w t)) (f (w t)) y)

omit K in
theorem final_theorem_of_inputs (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hCoreInput7 : EntrywiseAnalyticAt.automorphicFormsClosure) (hcLe2 : torsionLevelFromThreeBounds) (hIdempotentExists : AlgebraicIdempotentExists) (id : ChartAnalyticityLaws) (pf : ValuationLowerBound2) (logDetDefect : BoundedGenericLift2) (un : PolyGrowthCongruentIsUnipotent) : ContinuationAlongContractible :=
    fun D K k r θ auxParam c θ' S ι _ j f o _ ex m hm rk => by
  have := locallyPathConnected_open K.toThetaCoordinateChange o
  obtain ⟨e, he, -⟩ := hIdempotentExists D
  let J : Option ι → ℕ := fun i => i.elim 0 j
  let F : Option ι → ComplexFunction2 D := fun i => i.elim 1 f
  have s1 : ∀ γ, EntrywiseAnalyticAt.certificateBoxes D γ (k * J none) (F none) = 1 := fun γ => funext fun y => (congrArg (1 / ·) (pow_zero _)).trans (div_one _)
  have hFProp : ∀ i, TaggedMatrixRank D (k * J i) (F i) := Option.rec ⟨(relMatrix D).one_mem, (Set.finite_singleton 1).subset (by
    rintro _ ⟨γ, -, rfl⟩; exact funext fun y => congrFun (s1 γ) y)⟩ rk
  obtain ⟨B, _, ρ, r1, r2, hBSpec, hRhoSpec⟩ := weightLevelSet cn hCoreInput7 hFProp
  have : Nonempty B := (r2 1 (one_mem _)).nonempty
  simp only [← Finset.mul_sum] at hRhoSpec
  choose P hP hPEq12 using fun w => auxParam.2.2.2.2 _ _ (hRhoSpec w)
  have hOkProp := fun (d : HasBoundedDuplicationModel D) i f h => (logDetDefect D K _ f _ d.ok.1 ((pf D K k r θ auxParam _ d.ok.1 i).1 f h)).1 d rfl
  have hFExt := fun (d : HasBoundedDuplicationModel D) k f f' h => ((hBlockEnd D K d).2.2.2.1 k f f' h).2.2.2.1
  let localRep := fun x (G : Vec2 D.n ℝ → Option ι → ℂ) => ∃ d, FieldInequalityAt K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * J i) (F i) (G · i)
  have cg : ∀ x, ∀ g g', localRep x g → g =ᶠ[𝓝[D.X] x] g' → localRep x g' := fun x g g' ⟨d, a, b⟩ h =>
    ⟨d, a, fun i => (hFExt d _ _ _ (b i) _).2 (a.2.1 ▸ h.mono fun z p => congrFun p i)⟩
  have hLocalGen : ∀ x ∈ S, ∃ g : B → Vec2 D.n ℝ → Option ι → ℂ, (∀ b i, isChartAnalyticAt D (g b · i) x) ∧ (∀ᶠ z in 𝓝[D.X] x, (∀ b, g b z none = 1) ∧
      ∀ w : B ⊕ B → Option ι, ∑ b, ∏ t, g b z (w t) = eval (θ' z) ((P w).map (c.σ : ℂ →+* ℂ))) ∧ (∀ b, localRep x (g b)) ∧
      (∀ h, localRep x h → ∃ b, g b =ᶠ[𝓝[D.X] x] h) ∧ ∀ b b', g b =ᶠ[𝓝[D.X] x] g b' → b = b' := fun x hx => by
    obtain ⟨d, d1, rfl, d3⟩ := ex x hx
    choose g hg using fun b i => hOkProp d _ _ ((r1 b).2 i)
    refine ⟨fun b z i => g b i z, fun b i => ((hBlockEnd D K d).2.2.2.1 _ _ _ (hg b i)).2.1, (eventually_all.2 fun b =>
      (hFExt d _ _ _ (hg b none) 1).1 ?_).and (eventually_all.2 fun w => (hFExt d _ _ _ (j_sum K hBlockEnd (fun b => j_prod K hBlockEnd
        (fun t => hg b (w t)) Finset.univ) Finset.univ) _).1 ?_), fun b => ?_, fun h ⟨d', a, p⟩ => ?_, fun b b' p => hBSpec b b' fun i => ?_⟩
    · rw [s1]
      exact j_prod K hBlockEnd (k := fun i : Empty => 0) (f := 0) (f' := 0) (fun i => i.elim) ∅
    · rw [← Finset.mul_sum, ← d1]
      exact (j_left_iff_eventuallyEq K hBlockEnd ((hBlockEnd D K d).2.2.2.2.1 _ _ _ _ _ _ d3 (hP w))).2 (eventually_mem_nhdsWithin.mono fun z p => (hPEq12 w z p).symm)
    · obtain ⟨d', a1, a2, a3⟩ := slotDegree K cn hcLe2 hBlockEnd d (r1 b).1
      exact ⟨d', ⟨a1.trans d1, a2, fun i => a3 _ _ _ ((j_left_iff_eventuallyEq K hBlockEnd (d3 i)).2 (eventually_mem_nhdsWithin.mono fun z p =>
        (slash_eq_of_invariant cn (auxParam.2.2.1 i) (r1 b).1 p).symm))⟩, fun i => a3 _ _ _ (hg b i)⟩
    · obtain ⟨-, β, b1, -, -, b2⟩ := un D K k r θ auxParam e d d' θ' he d3 (a.1.trans d1.symm) a.2.1 a.2.2
      obtain ⟨b, q⟩ := r2 β b1
      exact ⟨b, (eventually_all.2 fun i => (hFExt d _ _ _ (hg b i) _).1 ((j_left_iff_eventuallyEq K hBlockEnd ((b2 _ _ _).1 (p i))).2
        (eventually_mem_nhdsWithin.mono (q i)))).mono fun z => funext⟩
    · exact (id D _).2.2 _ D.X (fun z p => ⟨p, self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
        (fun z p => ⟨(id D _).1.1 ((r1 b).2 i).1.1 z p, (id D _).1.1 ((r1 b').2 i).1.1 z p⟩) _ d.ok.1
        ((j_left_iff_eventuallyEq K hBlockEnd ((hFExt d _ _ _ (hg b i) _).2 (p.mono fun z q => congrFun q i))).1 (hg b' i))
  choose h₀ hh using fun i => hOkProp c _ _ (hFProp i)
  obtain ⟨G, g1, g2⟩ := mono (TaggedIndex := localRep) (B := B) (fun x hx g g' a b => cg x g g' a (width3 o hx ▸ b)) (fun x₀ hx₀ => by
    obtain ⟨g₀, a1, a2, -⟩ := hLocalGen x₀ hx₀
    refine ⟨g₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin, (width3 o hx₀).le (eventually_eventually_nhdsWithin.2 a2), (width3 o hx₀).le
      (eventually_all.2 fun b => eventually_all.2 fun i => ((id D _).2.1 _ (o _ hx₀).1 (a1 b i)).2.1)] with x hx a2 a1
    obtain ⟨g, b1, b2, hgEventual, hgAnalytic, hgSpec⟩ := hLocalGen x hx
    have hOx := (o x hx).1
    have : ∀ b, ∃ b', g b =ᶠ[𝓝[D.X] x] g₀ b' := fun b => by
      by_contra! n
      choose i hi using fun b' => not_forall.1 fun p : ∀ i, ∀ᶠ z in 𝓝[D.X] x, g b z i = g₀ b' z i =>
        n b' ((eventually_all.2 p).mono fun z => funext)
      obtain ⟨b', p⟩ := exists_factor_eventually_zero (fun b' => ((chart_analytic_iff_analyticAt_pt K.toThetaCoordinateChange hOx).1 (b1 b (i b'))).sub ((chart_analytic_iff_analyticAt_pt K.toThetaCoordinateChange hOx).1 (a1 b' (i b'))))
        Finset.univ (((eventually_nhdsWithin_iff_chart K.toThetaCoordinateChange hOx).1 (b2.and a2)).mono fun v ⟨p, q⟩ =>
          (profileMoment _ _ p.1 q.1 (fun w => (p.2 w).trans (q.2 w).symm) b).elim fun b' p =>
            Finset.prod_eq_zero (Finset.mem_univ b') (sub_eq_zero.2 (congrFun p _)))
      exact hi b' ((eventually_nhdsWithin_iff_chart K.toThetaCoordinateChange hOx).2 (p.mono fun v => sub_eq_zero.1))
    choose π hπ using this
    have sj := Finite.injective_iff_surjective.1 fun b b' (p : π b = π b') => hgSpec b b' ((hπ b).trans (p ▸ (hπ b').symm))
    rw [width3 o hx]
    refine ⟨sj.forall.2 fun b => cg _ _ _ (hgEventual b) (hπ b), fun h p => ?_⟩
    obtain ⟨b, q⟩ := hgAnalytic h p
    exact ⟨π b, (hπ b).symm.trans q, sj.forall.2 fun b' q' => congrArg π (hgSpec _ _ ((hπ b').trans (q'.trans q.symm)))⟩)
    m (g₀ := fun z i => h₀ i z) ⟨c, ⟨rfl, rfl, hm⟩, hh⟩
  exact ⟨fun i z => G z (some i), fun i => (hFExt c _ _ _ (hh (some i)) _).2 (width3 o m ▸ g1.mono fun z p => congrFun p _),
    fun x hx => (g2 x hx).imp fun d a => ⟨a.1, fun i => a.2 (some i)⟩⟩

end PureShimura2.scaleFactor5.Ab
