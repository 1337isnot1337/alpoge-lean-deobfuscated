/- Reading edition
Proves a root of a monic polynomial over integral coefficients is integral, and uses this
to find specialization points for every automorphism fixing algebraic numbers, giving the
homogeneous height comparison statement.
-/

import P.PureShimura.C.ChartAnalyticity
import P.Siegel.C.CongruenceAndFinalAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.E
open Matrix Complex MvPolynomial PureShimura2.Datum2 Filter Topology
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval diagonalEqualizer HasPermutationExpansion ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 upperRay netParams shiftedRenamedPoly isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint IsSpanQuotient upper_companion bracket2 reindex_finSuccEquiv_apply)
open Siegel2.AnalyticUniformization (upperHalf)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open Siegel2.uniformHeightOrSubspace Siegel2.uniformHeightOrSubspace.encodedChartWitness Metric
open Siegel2.FrobeniusProjectiveFiltration (ResiduePowerLifting var_mem_rational_hull val_of_cleared_denominator alg_equiv_fixes_var eval_hom_injective)

theorem integral_of_monic_polynomial_root {R A κ : Type} [CommRing R] [CommRing A] (j : R →+* A) {x : κ → A} (hx : ∀ k, j.IsIntegralElem (x k))
    {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : A} (e : p.eval₂ (aeval x).toRingHom a = 0) :
    j.IsIntegralElem a := by
  letI := j.toAlgebra
  refine isIntegral_trans (A := integralClosure R A) a ⟨p.map (aeval fun k => ⟨x k, hx k⟩).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← e]
  exact congrArg (p.eval₂ · a) (ringHom_ext' (RingHom.ext_int _ _) fun c => by simp)

theorem degree_closure_realization (hMonomialLiftAux : Siegel2.AlgebraicLocusFromLocalCharts) (hP1 : Siegel2.F.hMulBound6) (hX : HasLocalProductExpansion.HolomorphicFunctionAxioms) {D : Datum2} {C : D.ThetaFamilyData} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : BoundedIndexData C m}
    {g : ActionDatum} {Λ : BoxOutputIndex C ζ m₀ l Y'} {R : pairConsistencyIndicator D g} {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (baseMultiplicity g n m)} {Γ : Subgroup (SubFamily g)} (G : BoundedRepresentation Λ L)
    (hU : ∀ j a, G.U j a ∈ integralClosureSubring T) (cast_val_of_dvd : RestrictsWithDiagonal I ζ T ξ Y J R 𝒮 Γ) (hSpecialize4 : ∀ p ∈ 𝒮, ∃ φ : integralClosureSubring T →+* ℂ, IsSpecialization4 I G T ξ R (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : L ≃ₐ[baseKernel T] L) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, IsSpecialization4 I G T ξ R (fun a => G.j (s a)) p := by
  classical
  obtain ⟨hT, hξ⟩ := cast_val_of_dvd.bas
  let x : Fin m ⊕ Bool × Λ.A → L := Sum.elim ξ fun k => G.U k.1 k.2
  let f : StepFiber g (Fin m) → Fin m ⊕ Bool × Λ.A → ℂ := fun q => Sum.elim q.2 fun k => Λ.U I.c₀ (R.pt k.1 q.1) k.2
  have hx : ∀ k, x k ∈ integralClosureSubring T := Sum.forall.2 ⟨hξ, fun k => hU _ _⟩
  let cls : Γ → Bool → Λ.G := fun γ b => Λ.ι (R.ρ b γ)
  have hClassInv : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (actFiber γ.1 p.2) = f (actFiber δ.1 p.2) := fun γ δ e p hp =>
    funext (Sum.forall.2 ⟨fun _ => rfl, fun k => congrFun ((theta_coordinates_monodromy_transform cast_val_of_dvd hp γ k.1).trans ((congrArg (Λ.slotDegree ·⁻¹ _)
      (congrFun e k.1)).trans (theta_coordinates_monodromy_transform cast_val_of_dvd hp δ k.1).symm)) k.2⟩)
  have hEvalRename : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (complexify2 (shiftedRenamedPoly J))) =
      eval (netParams w) (complexify2 (shiftedRenamedPoly J)) := fun w => eval_rename _ _ _
  have hReindexInverse : ∀ w : Option (Fin n) → ℂ, netParams (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (eq_optionEquiv_iff.2 fun _ => rfl).symm
  let φ' : integralClosureSubring T →+* ℂ := (G.j.comp (s : L →+* L)).comp (integralClosureSubring T).subtype
  have hValEqJ : ∀ a ∈ integralClosureSubring T, val φ' a = G.j (s a) := fun a ha => val_of_cleared_denominator φ' ha
  obtain ⟨q, hq, e⟩ := specialization_mem hMonomialLiftAux hP1 x hx G.j (rename (finSuccEquiv n).symm (complexify2 (shiftedRenamedPoly J)))
    {a | ∃ q, (netParams a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := cast_val_of_dvd.cast_val_of_dvd.2.1.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [hReindexInverse], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [hEvalRename]; exact (cast_val_of_dvd.cast_val_of_dvd.1.mem _ hq).1)
    (fun point h0 => by
      rw [hEvalRename] at h0
      obtain ⟨r, hr, 𝓑, hNbhd, hScaled, hTag⟩ := cast_val_of_dvd.cast_val_of_dvd.1.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (actFiber (Function.invFun cls c).1 (t (netParams w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ hNbhd, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (hScaled t ht).2 (netParams w) (reindex_mem_ball hr hw)
        have hm' := fun w hw => cast_val_of_dvd.cast_val_of_dvd.1.exists_stabilize_of_monotone _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (netParams (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (netParams w)) w :=
          ((hScaled t ht).1 _ (reindex_mem_ball hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => actFiber (Function.invFun cls c).1 (t (netParams w))) w :=
          (DifferentiableAt.comp (g := act5 (Function.invFun cls c).1) (f := fun w => (t (netParams w)).1) w
            ((FunctionalTranscendence.action_identities_hold g _).2 _ (point_mem_domain_of_mem cast_val_of_dvd (hm w hw))).1.differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) w
            (analytic_theta_coordinate_chart hX R (point_mem_domain_of_mem cast_val_of_dvd (hm' w hw)) Λ ((cast_val_of_dvd.periodPoints2 _ (hm' w hw)).1.2 b).2.1 a).differentiableAt d2.fst
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := hTag _ hq (reindex_mem_ball hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = actFiber γ (t (netParams a.1)) from e']
        exact hClassInv ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (netParams a.1, t (netParams a.1)) ((hScaled t ht).2 _ (reindex_mem_ball hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, hLeMul3, u4⟩, hφ⟩ := hSpecialize4 _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (eq_optionEquiv_iff.1 (rfl : netParams a.1 = netParams a.1) i).trans (eq_optionEquiv_iff.1 u1 i).symm
      · exact Sum.forall.2 ⟨hLeMul3, fun k => (u4 _ _).symm⟩)
    φ' (fun b hb => by rw [hValEqJ b (mem_closure_of_isAlgebraic hb), hs b hb])
    (by
      have e1 : (eval (netParams fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (intPolyEval T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [netParams, intPolyEval, hValEqJ _ (var_mem_rational_hull T i), alg_equiv_fixes_var]
      rw [hEvalRename]
      have hNeZero37 : J ≠ 0 := fun hNeZero37 => cast_val_of_dvd.nd.1 (by rw [hNeZero37]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) hNeZero37 ?_
      refine eval_hom_injective hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (MvPolynomial.X 0 * J)).symm.trans h0)
  exact ⟨_, hq, congrArg netParams (funext fun i => hValEqJ _ (var_mem_rational_hull T i)), fun i => (congrFun e (.inl i)).symm.trans (hValEqJ _ (hξ i)),
    fun j a => (hValEqJ _ (hU j a)).symm.trans (congrFun e (.inr (j, a)))⟩

theorem height_bound_of_coordinate_selection (hC : FunctionalTranscendence.ZeroProductOnConnectedCover) (hX : HasLocalProductExpansion.HolomorphicFunctionAxioms) (hE : ResiduePowerLifting) (hMonomialLiftAux : Siegel2.AlgebraicLocusFromLocalCharts) (hP1 : Siegel2.F.hMulBound6) : HomogeneousHeightComparison := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ m₀ l Y' Λ cast_val_of_dvd p₀ hp₀ hind => ?_⟩
  classical
  obtain ⟨hT, hξ⟩ := cast_val_of_dvd.bas
  haveI : Nontrivial (encodedChartWitness.EntrywiseAnalyticAt 𝒮) := (evalRingHom4 ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (encodedChartWitness.EntrywiseAnalyticAt 𝒮) := ⟨fun {a b} e =>
    let ⟨F, hF, hFEq14⟩ := a.2
    let ⟨G, hG, hGEq⟩ := b.2
    (hC _ _ _ _ _ _ cast_val_of_dvd.cast_val_of_dvd.1 cast_val_of_dvd.cast_val_of_dvd.2.1.isPreconnected F G fun p k => ⟨hF p k, hG p k, (congrArg₂ (· * ·) (hFEq14 ⟨p, k⟩)
      (hGEq ⟨p, k⟩)).symm.trans (congrArg (evalRingHom4 ⟨p, k⟩) e)⟩).imp (fun h => ext_of_eval_eq fun p => (hFEq14 p).trans (h p p.2))
        fun h => ext_of_eval_eq fun p => (hGEq p).trans (h p p.2)⟩
  haveI := NoZeroDivisors.to_isDomain (encodedChartWitness.EntrywiseAnalyticAt 𝒮)
  let W : Fin (n + 1) → encodedChartWitness.EntrywiseAnalyticAt 𝒮 := fun i => analyticElement (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let evalHom : MvPolynomial (Fin (n + 1)) ℚ →+* encodedChartWitness.EntrywiseAnalyticAt 𝒮 := eval₂Hom ((constantLift 𝒮).comp (algebraMap ℚ ℂ)) W
  have hComp : ∀ p : 𝒮, (evalRingHom4 p).comp evalHom = polyEval2 fun i => p.1.1 (finSuccEquiv n i) := fun p => ringHom_ext2 fun i => by
    rw [polyEval_X, RingHom.comp_apply, eval₂Hom_X']; rfl
  have hIntegral : ∀ i, evalHom.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((constantLift 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact evalHom.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → evalHom.IsIntegralElem (constantLift 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map MvPolynomial.C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (evalHom.comp MvPolynomial.C) ((constantLift 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let coordFuns : Fin m → encodedChartWitness.EntrywiseAnalyticAt 𝒮 := fun i => analyticElement (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, evalHom.IsIntegralElem (coordFuns i) := fun i => by
    obtain ⟨q, hq, e⟩ := mem_closure_iff_isIntegralElem.1 (hξ i)
    refine ⟨q, hq, ext_of_eval_eq fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := cast_val_of_dvd.periodPoints2 p p.2
    rw [Polynomial.hom_eval₂, hComp, map_zero, ← funext (eq_optionEquiv_iff.1 e1), show evalRingHom4 p (coordFuns i) = val φ (ξ i) from e2 i]
    exact eval_specialization_eq_zero φ (hξ i) e
  let U : Bool → Λ.A → encodedChartWitness.EntrywiseAnalyticAt 𝒮 := fun b a => analyticElement (fun p => Λ.U I.c₀ (R.pt b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) (analytic_theta_coordinate_chart hX R (point_mem_domain_of_mem cast_val_of_dvd hp) Λ ((cast_val_of_dvd.periodPoints2 p hp).1.2 b).2.1 a)
      (analyticAt_fst.comp analyticAt_snd)
  have iU : ∀ b a, evalHom.IsIntegralElem (U b a) := fun b a => by
    obtain ⟨q, hqSmall, hqSpec⟩ := Λ.small I.c₀
    refine integral_of_monic_polynomial_root evalHom (fun c => iX (I.u b c)) hqSmall.1 (ext_of_eval_eq fun p => ?_)
    obtain ⟨a1, a2, a3⟩ := (cast_val_of_dvd.periodPoints2 p p.2).1.2 b
    rw [Polynomial.hom_eval₂, map_zero, ← hqSpec _ a1 a2 a]
    exact congrArg (q.eval₂ · _) (ringHom_ext' (RingHom.ext_int _ _) fun c =>
      (congrArg (evalRingHom4 p) (aeval_X (fun c => coordFuns (I.u b c)) c)).trans ((a3 c).trans (aeval_X _ c).symm))
  obtain ⟨embedding, φ₀, e1, e2⟩ := cast_val_of_dvd.periodPoints2 p₀ hp₀
  have hAlgIndep : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := exists_extension5 hT φ₀ (by rw [funext (eq_optionEquiv_iff.1 e1)]; exact hAlgIndep)
  have hjT : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (var_mem_rational_hull T i)).trans (eq_optionEquiv_iff.1 e1 i)
  have hjXi : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := integral_values_lift_and_extend hE hT.1 evalHom (evalRingHom4 ⟨p₀, hp₀⟩) j (by
    rw [hComp]; exact ringHom_ext2 fun i => by rw [polyEval_X, RingHom.comp_apply, polyEval_X, hjT])
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : BoundedRepresentation Λ L := ⟨V, j, (R.pt · p₀.2.1)⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : integralClosureSubring T →+* ℂ, IsSpecialization4 I G T ξ R (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (evalRingHom4 ⟨p, hp⟩)
    exact ⟨ψ, ⟨eq_optionEquiv_iff.2 fun i => hψ _ (hIntegral i) _ (hjT i), fun i => (hψ _ (iX i) _ (hjXi i)).symm,
      fun b a => hψ _ (iU b a) _ (v2 b a)⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, v2⟩, ⟨eq_optionEquiv_iff.2 hjT, fun i => (hjXi i).symm, v2⟩, fun p hp => (h3 p hp).imp fun _ => And.left,
    fun p hp e => ?_, degree_closure_realization hMonomialLiftAux hP1 hX G v1 cast_val_of_dvd h3⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext hjXi]; exact embedding
  · obtain ⟨ψ, ⟨u1, hLeMul3, hPsiSpec⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := exists_extension5 hT ψ (by rw [funext (eq_optionEquiv_iff.1 u1), e]; exact hAlgIndep)
    obtain ⟨s, hs⟩ := exists_algEquiv_compose hT j j' fun i => by rw [hj' _ (var_mem_rational_hull T i), eq_optionEquiv_iff.1 u1 i, e, hjT]
    have k : ∀ a ∈ integralClosureSubring T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (mem_closure_of_isAlgebraic h)).trans (ha a h)),
      eq_optionEquiv_iff.2 fun i => (k _ (var_mem_rational_hull T i)).trans (eq_optionEquiv_iff.1 u1 i), fun i => (hLeMul3 i).trans (k _ (hξ i)).symm,
      fun b a => (k _ (v1 b a)).trans (hPsiSpec b a)⟩

end PureShimura2.H.E
