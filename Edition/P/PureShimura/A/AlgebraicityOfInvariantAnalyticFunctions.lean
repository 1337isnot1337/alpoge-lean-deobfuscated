/- Reading edition
Shows locally invertible analytic coordinates admit inverses, that the image of the
uniformizing map is the zero locus of a prime ideal, and that invariant analytic functions
with exponential growth are algebraic over the coordinates.
-/

import P.Shimura.M.MixedShimuraFrameFormsAndEmbeddings
import P.PureShimura.D.DischargedHypothesesAssembly
import P.PureShimura.T.ThetaCoordinateDominanceBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FunctionalTranscendence.P
open Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization
open MixedShimura2.AnalyticUniformization.P (multivalued_algebraic_of_growth analyticAt_eval3 analyticAt_eval_constraint property_reindex algebraic_relation_reindex eq_zero_of_eventually_eval_zero root_of_dvd_pow)
open Matrix Complex Filter Topology Metric
variable {G : ActionDatum} {m : Type} [Fintype m] (U : Uniform2 G m)

theorem eventual_height_le_epsilon_mul {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair G d e)} {Γ : Subgroup (SubFamily G)}
    (hS : IsEquivariantSheetCover h S Γ) (F : ParameterFiberPair G d e → ℂ) (hA : ∀ p ∈ S, AnalyticAt ℂ F p) (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, actFiber γ p.2) = F p)
    (hE : ∀ β, Lift h S β → ExpGrowthBounded fun u => F (β u)) : isAlgebraicOver S Prod.fst F := by
  obtain ⟨P, P0, hP⟩ := multivalued_algebraic_of_growth h (extensionCandidates S F) (imported_section_input d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, b1, b2, first_index_card_le_two_pow_T⟩ := exists_finite_analytic_sections hS hF hw
    refine ⟨r, hr, _, b1.image _, ?_, first_index_card_le_two_pow_T⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((b2 σ hσ).2 x hx))
      (analyticAt_id.prod ((b2 σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, b1, b2, first_index_card_le_two_pow_T⟩ := exists_finite_lifts_covering plurisubharmonic_input hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (b2 β hβ)
    obtain ⟨M, hM⟩ := (b1.image C).bddAbove
    refine ⟨|M|, fun u u1 hUBound v hWitness => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := first_index_card_le_two_pow_T u (by linarith) v hWitness
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 hUBound).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem analyticAt_coord_family (f : archimedeanSum G → m) {v : Point3 G} (hWitness : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.hAnalytic2 v hWitness) (f p)

theorem exists_local_analytic_inverse (f : archimedeanSum G → m) {v : Point3 G} (hWitness : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : Point3 G → Point3 G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := analytic_inverse_function _ _ v (analyticAt_coord_family U f hWitness) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact hWitness))

theorem zariski_closure_is_submonoid (fill : Siegel2.AlgebraicLocusFromLocalCharts) (f : archimedeanSum G → m) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1))
    (hx : ∀ j, isAlgebraicOver U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) : ∃ P, IsDefiningPrime U P := by
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, hWitness, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => analyticAt_eval3 (U.hAnalytic2 y hy) b) hc hWitness ?_
    filter_upwards [(analyticAt_eval3 (U.hAnalytic2 v hWitness) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds hWitness] with y theta_mem_projective_cone y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left theta_mem_projective_cone
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (archimedeanSum G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (archimedeanSum G)) _ pr rfl
    (binary_field_input2 m _ _ (f ∘ e) pr (property_reindex (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => algebraic_relation_reindex (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := exists_local_analytic_inverse U f hv1 hi
    refine eq_zero_of_eventually_eval_zero (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, polyEvalAt P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, polyEvalAt, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v hWitness => ?_)
    rw [← ev]
    exact hP v hWitness
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.hAnalytic2.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, hWitness, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v hWitness (ball_subset_closedBall b)
    exact ⟨_, k, (U.exists_stabilize_of_monotone γ hγ v hWitness).2⟩
  · rintro _ ⟨v, hWitness, rfl⟩ -
    let L : (Fin (Fintype.card (archimedeanSum G)) → ℂ) →L[ℂ] Point3 G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using hWitness)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.hAnalytic2 _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.hAnalytic2 v hWitness).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', hDerivativeSpec⟩ := U.theta_tangent_eq_zero_of_proportional v hWitness
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at hDerivativeSpec
    rw [d2.fderiv]
    intro a b k
    have hFDerivImagesEq : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have hLImagesEq : L a = L b := hDerivativeSpec (by simp only [ContinuousLinearMap.comp_apply, hFDerivImagesEq])
    funext i
    simpa [L] using congrFun hLImagesEq (e i)

theorem algebraic_of_invariant_analytic {P} (f : archimedeanSum G → m) (hDataZ : IsDefiningPrime U P) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) {φ} (hφ : AnalyticOnNhd ℂ φ U.Ω)
    (hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (act5 γ v) = φ v) (ht : ShiftChainCondition U φ) : isAlgebraicOver U.Ω (fun v p => U.x v (f p)) φ := by
  choose R hRPos6 hR using exists_poly_eval_ne_zero imported_curve_input common_relation_divisibility paired_row_product2 binary_field_input2 integral_scaling_height G m U P f hDataZ
  obtain ⟨Q, hQ⟩ := common_relation_divisibility _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [hRPos6 j, j.elim])
  have hPointwiseOnSet : ∀ p ∈ exists_two_coordinate_family U Q, MatchedBasic U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, hTFinite, hT⟩ := eventual_height_le_epsilon_mul (matched_locus_cover G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : ParameterFiberPair G (archimedeanSum G) Empty => p.2.1) (hφ _ (hPointwiseOnSet p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (hPointwiseOnSet p hp).2.1) fun β hβ => ht _ (exists_root_of_pow_eq G m _ Empty U Q _ β hPointwiseOnSet hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) hTFinite,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => polyEvalAt (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v hWitness => analyticAt_eval_constraint (analyticAt_coord_family U f hWitness) (hφ v hWitness) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := exists_local_analytic_inverse U f hv1 hi
  filter_upwards [a1, (analyticAt_coord_family U f hv1).continuousAt.eventually a2.eventually_nhds] with v b1 b2
  simp only [polyEvalAt, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    b2.self_of_nhds.1.prod analyticAt_const, by simp only [b1], ?_⟩
  filter_upwards [b2, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact root_of_dvd_pow k this
  · exact j.elim

theorem boundedDenominator_holds3 (fill : Siegel2.AlgebraicLocusFromLocalCharts) : MixedShimura3.invariantCoordinateExtension := by
  intro G m _ U P Λ φ hDataZ hc le hAuxCondition hAnalytic2 inv ht
  obtain ⟨v, hWitness⟩ : U.Ω.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => hDataZ.1.ne_top (Ideal.radical_eq_top.1 (by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hDataZ.2, e, Set.image_empty, MvPolynomial.vanishingIdeal_empty]))
  obtain ⟨f, hf⟩ := U.theta_tangent_eq_zero_of_proportional v hWitness
  let V : Uniform2 G m := ⟨Λ, U.Ω, U.x, U.isOpen, fun γ h => U.boundary_condition_of_approx γ (le h), fun γ h => U.exists_stabilize_of_monotone γ (le h), U.hAnalytic2, U.theta_tangent_eq_zero_of_proportional, fun K k => by
    obtain ⟨K', a, b, c⟩ := U.proper K k
    refine ⟨⋃ q : U.Γ ⧸ Λ.subgroupOf U.Γ, act5 (q.out⁻¹).1 '' K', Set.iUnion_subset fun q => Set.image_subset_iff.2 fun y h =>
      (U.exists_stabilize_of_monotone _ (q.out⁻¹).2 y (a h)).1, isCompact_iUnion fun q => b.image_of_continuousOn fun y h =>
        ((action_identities_hold G y).2 _ (U.boundary_condition_of_approx _ (q.out⁻¹).2 y (a h))).1.continuousAt.continuousWithinAt, fun y h h' => ?_⟩
    obtain ⟨γ, i, j⟩ := c y h h'
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf U.Γ) ⟨γ, i⟩
    refine ⟨_, Λ.inv_mem s.2, Set.mem_iUnion.2 ⟨QuotientGroup.mk ⟨γ, i⟩, _, j, ?_⟩⟩
    rw [← (((action_identities_hold G y).2 γ (U.boundary_condition_of_approx γ i y h)).2.2.2 _).2, e]
    simp⟩
  let V' : Uniform2 G (Option m) := ⟨Λ, U.Ω, fun v o => o.elim (φ v) (U.x v), U.isOpen, V.boundary_condition_of_approx, fun γ h y i =>
    ⟨(V.exists_stabilize_of_monotone γ h y i).1, by rw [inv γ h y i, (U.exists_stabilize_of_monotone γ (le h) y i).2]⟩, fun y i => analyticAt_pi_iff.2
      (Option.rec (hAnalytic2 y i) (analyticAt_pi_iff.1 (U.hAnalytic2 y i))), fun y i => (U.theta_tangent_eq_zero_of_proportional y i).elim fun f h => ⟨some ∘ f, h⟩, fun K k =>
    (V.proper _ (k.image (continuous_pi fun j => continuous_apply (some j)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun y i j => h.2.2 y i ⟨_, j, rfl⟩⟩⟩
  exact ⟨V', rfl, rfl, rfl, zariski_closure_is_submonoid V' fill (some ∘ f) hc hWitness hf
    (Option.rec (algebraic_of_invariant_analytic V f hDataZ hc hWitness hf hAnalytic2 inv ht) (exists_poly_eval_ne_zero imported_curve_input common_relation_divisibility paired_row_product2 binary_field_input2 integral_scaling_height G m U P f hDataZ))⟩
end PureShimura2.FunctionalTranscendence.P
