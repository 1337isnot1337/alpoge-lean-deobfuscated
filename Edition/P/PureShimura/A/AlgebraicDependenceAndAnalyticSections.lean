/- Reading edition
Shows nonzero polynomial relations give algebraic dependence, constructs analytic sections
over finite coordinate projections, selects coordinate projections on charts, and finds
generic points avoiding a polynomial in a closed piece.
-/

import P.PureShimura.Z.ZilberPinkStructuralHypotheses
import P.PureShimura.U.UniformizationAssembly
import P.PureShimura.T.ThetaChartAlgebraicityCriterion
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FunctionalTranscendence
open Matrix Complex Filter Topology Metric Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization MvPolynomial
open MixedShimura2.AnalyticUniformization.P (root_of_dvd_pow)

theorem dependent_of_polynomial_relation {κ : Type} {n : ℕ} {P : Ideal (MvPolynomial κ ℂ)} {j : Fin n → κ} {q : MvPolynomial κ ℂ}
    (h : ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧
      aeval (Fin.cons q fun a => X (j a) : Fin (n + 1) → MvPolynomial κ ℂ) R ∈ P) :
    isAlgebraicOver (zeroLocus ℂ P) (fun z => z ∘ j) fun z => eval z q := by
  obtain ⟨R, hRPos6, h⟩ := h
  refine ⟨finSuccEquiv ℂ n R, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 hRPos6, fun z hz => ?_⟩
  have hOneLeZ2 := mem_zeroLocus_iff.1 hz _ h
  rw [polyEvalAt, ← eval_eq_eval_mv_eval', ← hOneLeZ2, comp_aeval_apply, aeval_eq_eval]
  congr 2
  funext a
  refine Fin.cases ?_ (fun a => ?_) a <;> simp
theorem exists_analytic_section_of_projection (hAnalyticInput3 : existsSeparableSystem) (f1 : pairedRowProduct) (hCombined3 : IntegralScalingHeightBound) {G : ActionDatum} {m d : Type} [Fintype m] [Fintype d] (U : Uniform2 G m)
    {P : Ideal (MvPolynomial m ℂ)} (hDataZ : zeroLocus ℂ P ⊆ U.x '' U.Ω) (i : d → m) (t1 : isZariskiDenseOn (zeroLocus ℂ P) fun z => z ∘ i)
    (t2 : ∀ j, isAlgebraicOver (zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) : ∃ (w0 : d → ℂ) (σ : (d → ℂ) → Point3 G),
    ∀ᶠ w in 𝓝 w0, AnalyticAt ℂ σ w ∧ σ w ∈ U.Ω ∧ U.x (σ w) ∈ zeroLocus ℂ P ∧ U.x (σ w) ∘ i = w := by
  choose R hRPos6 hR using t2
  obtain ⟨Q, hQ⟩ := hAnalyticInput3 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [hRPos6 j, j.elim])
  have hZeroLocus : ∀ z ∈ zeroLocus ℂ P, ∀ j, polyEvalAt (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
    let ⟨_, _, k⟩ := hQ (.inl j)
    root_of_dvd_pow k (hR j z hz)
  obtain ⟨w0, σ, hSigma, hSigmaSpec⟩ := hCombined3 G m _ U Q _ i (by
    simp only [zeroLocus, Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) hDataZ hZeroLocus fun w hw => by
    obtain ⟨z, hOneLeZ2, hzSpec⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ t1 hZeroLocus w hw
    exact ⟨z, zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus P) hOneLeZ2, hzSpec⟩
  exact ⟨w0, Prod.fst ∘ σ, ((analyticAt_fst.comp hSigma).eventually_analyticAt.and hSigmaSpec).mono fun w h => ⟨h.1, h.2.1.2.1, h.2.2⟩⟩
theorem exists_coordinate_projection_on_chart (k1_2 : Siegel2.F.AdjointPairs) (k2 : Siegel2.F.OperatorAnticommutators) (tensor2 : Siegel2.F.ModelDimensionFormula) (f2 : BinaryField) {A κ : Type} [Fintype κ] {Y W W' : Set A}
    {θ : A → κ → ℂ} {𝒯} (hModel18 : Siegel2.F.ImportedModel Y θ 𝒯) (hW : Siegel2.F.Subvariety2 Y (Siegel2.F.coordForm θ) W) (hW' : Siegel2.F.Closed2 Y (Siegel2.F.coordForm θ) W')
    {theta_mem_projective_cone : A} {c₀ : κ} {𝒰 : Finset κ} (s2 : c₀ ∈ 𝒰) (hy : theta_mem_projective_cone ∈ W ∩ nonvanishingLocus Y θ 𝒰) (ny : theta_mem_projective_cone ∉ W') :
    ∃ j : Fin (Siegel2.F.dim Y (Siegel2.F.coordForm θ) W) → κ, isZariskiDenseOn (W ∩ nonvanishingLocus Y θ 𝒰) (fun x => Siegel2.F.embed2 θ c₀ x ∘ j) ∧
      (∀ o, isAlgebraicOver (W ∩ nonvanishingLocus Y θ 𝒰) (fun x => Siegel2.F.embed2 θ c₀ x ∘ j) fun x => ratioCoords2 θ c₀ 𝒰 x o) ∧
      ∃ R, R ≠ 0 ∧ ∀ x ∈ W ∩ nonvanishingLocus Y θ 𝒰, x ∈ W' → eval (Siegel2.F.embed2 θ c₀ x ∘ j) R = 0 := by
  have nz : ∀ x ∈ nonvanishingLocus Y θ 𝒰, θ x c₀ ≠ 0 := fun x h => Finset.prod_ne_zero_iff.1 h.2 _ s2
  obtain ⟨k, G, hG, g1, g2⟩ : ∃ (k : ℕ) (G : MvPolynomial κ ℂ), G.IsHomogeneous k ∧ (∀ x ∈ W', eval (θ x) G = 0) ∧
      eval (θ theta_mem_projective_cone) G ≠ 0 := by
    obtain ⟨T, hT, rfl⟩ := hW'
    by_contra z
    refine ny ⟨hy.2.1, fun f hf => by_contra fun h => ?_⟩
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => hu.2 _ hf, h⟩
  have hr : ∀ x, eval (Siegel2.F.embed2 θ c₀ x) G = (θ x c₀)⁻¹ ^ k * eval (θ x) G := fun x =>
    (congrArg (eval · G) (funext fun i => div_eq_inv_mul _ _)).trans (PrimeFiltrationFamily.eval_smul_of_isHomogeneous6 hG _ _)
  have hEvalProd : ∀ x, eval (Siegel2.F.embed2 θ c₀ x) (∏ k ∈ 𝒰, X k) = (∏ k ∈ 𝒰, θ x k) / θ x c₀ ^ 𝒰.card := fun x => by
    simp [Siegel2.F.embed2, Finset.prod_div_distrib]
  have hEvalNe : ∀ x ∈ nonvanishingLocus Y θ 𝒰, eval (Siegel2.F.embed2 θ c₀ x) (∏ k ∈ 𝒰, X k) ≠ 0 := fun x h =>
    hEvalProd x ▸ div_ne_zero h.2 (pow_ne_zero _ (nz x h))
  have pr := (((k2 _ κ _ θ 𝒯 hModel18).2 c₀).1 W hW ⟨theta_mem_projective_cone, hy.1, nz _ hy.2⟩).1
  have rk := (k1_2 κ _ pr).1
  rw [← (tensor2 _ κ _ θ 𝒯 hModel18).2 W c₀ hW ⟨theta_mem_projective_cone, hy.1, nz _ hy.2⟩] at rk
  generalize Siegel2.F.dim Y (Siegel2.F.coordForm θ) W = d at rk ⊢
  obtain ⟨j, hj⟩ := (rk d).1 le_rfl
  have hProjMem : ∀ x ∈ W ∩ nonvanishingLocus Y θ 𝒰, Siegel2.F.embed2 θ c₀ x ∈ zeroLocus ℂ (Siegel2.F.hSegment θ c₀ W) := fun x a =>
    mem_zeroLocus_iff.2 fun p hp => mem_vanishingIdeal_iff.1 hp _ ⟨x, ⟨a.1, nz x a.2⟩, rfl⟩
  have t0 : isZariskiDenseOn (W ∩ nonvanishingLocus Y θ 𝒰) fun x => Siegel2.F.embed2 θ c₀ x ∘ j := fun R h =>
    hj R ((pr.mem_or_mem (x := ∏ k ∈ 𝒰, X k) (mem_vanishingIdeal_iff.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨_, -, rfl⟩ := hW.1
      rw [aeval_eq_eval, map_mul, hEvalProd, eval_rename]
      by_cases z : ∏ k ∈ 𝒰, θ x k = 0
      · rw [z, zero_div, zero_mul]
      · exact mul_eq_zero_of_right _ (h x ⟨a.1, a.1.1, z⟩)))).resolve_left fun e => hEvalNe _ hy.2 (hProjMem _ hy _ e))
  have t2 : ∀ k, isAlgebraicOver (zeroLocus ℂ (Siegel2.F.hSegment θ c₀ W)) (fun z => z ∘ j) fun z => z k := fun k => by
    obtain ⟨R, r⟩ := not_forall.1 fun h => d.not_succ_le_self ((rk _).2 ⟨Fin.cons k j, h⟩)
    have e : aeval (Fin.cons (X k) fun a => X (j a) : Fin (d + 1) → MvPolynomial κ ℂ) = rename (R := ℂ) (Fin.cons k j) :=
      algHom_ext fun a => by refine Fin.cases ?_ (fun a => ?_) a <;> simp
    simpa only [eval_X] using dependent_of_polynomial_relation (q := X k) ⟨R, (not_imp.1 r).2, e ▸ (not_imp.1 r).1⟩
  obtain ⟨u1, hU⟩ := f2 κ d _ j pr (fun R h => t0 R fun x a => h _ (hProjMem x a)) t2
  refine ⟨j, t0, ?_, (u1 G fun e => mul_ne_zero (pow_ne_zero _ (inv_ne_zero (nz _ hy.2))) g2 ((hr _).symm.trans
    (hProjMem _ hy _ e))).imp fun R h => ⟨h.1, fun x a b => h.2 _ (hProjMem x a) (by rw [hr, g1 x b, mul_zero])⟩⟩
  rintro (_ | k)
  · obtain ⟨p, p0, hp⟩ := dependent_of_polynomial_relation (j := j) (q := ∏ k ∈ 𝒰, X k) (hU _)
    refine ⟨p.reverse, by simpa using p0, fun x a => ?_⟩
    let _ := invertibleOfNonzero (hEvalNe x a.2)
    have := (Polynomial.eval₂_reverse_eq_zero_iff _ _ p).2 ((Polynomial.eval₂_eq_eval_map _).trans (hp _ (hProjMem x a)))
    beta_reduce at this
    rwa [invOf_eq_inv, hEvalProd, inv_div, Polynomial.eval₂_eq_eval_map] at this
  · exact (t2 k).imp fun _ h => ⟨h.1, fun x a => h.2 _ (hProjMem x a)⟩
theorem exists_generic_point_in_closed_piece {ι d E : Type} [Countable ι] [Nonempty ι] [Fintype d] [TopologicalSpace E] {w0 : d → ℂ} {p : (d → ℂ) → Prop}
    (h : ∀ᶠ w in 𝓝 w0, p w) {f : (d → ℂ) → E} {S : ι → Set E} (c : ∀ i, IsClosed (S i))
    (a : ∀ w, p w → ContinuousAt f w ∧ ∃ i, f w ∈ S i) {R : MvPolynomial d ℂ} (hRPos6 : R ≠ 0) :
    ∃ w i, eval w R ≠ 0 ∧ ∀ᶠ v in 𝓝 w, p v ∧ f v ∈ S i := by
  obtain ⟨r, hBall, b⟩ := nhds_basis_closedBall.eventually_iff.1 h
  obtain ⟨w, ⟨hWidthBound, periodVector3⟩, cube_apply_eq_zero⟩ := (dense_iUnion_interior_of_closed (f := fun i => closedBall w0 r ∩ f ⁻¹' S i ∪ (ball w0 r)ᶜ)
    (fun i => (ContinuousOn.preimage_isClosed_of_isClosed (fun w m => (a w (b m)).1.continuousWithinAt) isClosed_closedBall
      (c i)).union isOpen_ball.isClosed_compl) (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
        by_cases m : w ∈ ball w0 r
        · exact (a w (b (ball_subset_closedBall m))).2.imp fun i k => .inl ⟨ball_subset_closedBall m, k⟩
        · exact ⟨Classical.arbitrary ι, .inr m⟩))).inter_open_nonempty (ball w0 r ∩ {w | eval w R ≠ 0})
    (isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval R) continuous_const)) (by_contra fun e => hRPos6
      (MvPolynomial.funext fun w => (congrFun ((AnalyticOnNhd.eval_mvPolynomial R).eq_of_eventuallyEq analyticOnNhd_const
        (mem_of_superset (ball_mem_nhds w0 hBall) fun v m => by_contra fun z => e ⟨v, m, z⟩)) w).trans (map_zero _).symm))
  obtain ⟨i, k⟩ := Set.mem_iUnion.1 cube_apply_eq_zero
  exact ⟨w, i, periodVector3, mem_of_superset (inter_mem (isOpen_ball.mem_nhds hWidthBound) (mem_interior_iff_mem_nhds.1 k)) fun v m =>
    ⟨b (ball_subset_closedBall m.1), (m.2.resolve_right fun z => z m.1).2⟩⟩

theorem filteredWindow (k1_2 : Siegel2.F.AdjointPairs) (k2 : Siegel2.F.OperatorAnticommutators) (tensor2 : Siegel2.F.ModelDimensionFormula) (hAnalyticInput3 : existsSeparableSystem) (f1 : pairedRowProduct) (f2 : BinaryField) (hCombined3 : IntegralScalingHeightBound) (hWeight4 : ThetaRatioClosureStatement) (chartBound_scale : PeriodCoordinateTopology)
    (ub : UniformBounds2) : G.AnalyticCurveStatement := by
  intro D M κ _ θ 𝒯 hM h3 hB c' W W' c₀ V y hW hW' hY h0 _ hRest
  obtain ⟨c, hc⟩ := chartBound_scale D
  obtain ⟨a, ρ, hWeightControl, hAdmissibleSequence, hImageCondition, h₁, h₂⟩ := hc M
  obtain ⟨theta_mem_projective_cone, hy1, ny⟩ := Set.not_subset.1 hY
  have x1 : theta_mem_projective_cone ∈ D.X := by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact hy1.1
  obtain ⟨T, hT, 𝒰, s1, s2, hSpec⟩ := exists_chart_containing3 hB.model x1 (h0 theta_mem_projective_cone x1 ny)
  obtain ⟨U, -, hUSpec, hx, -⟩ := ub D c M a ρ hWeightControl hAdmissibleSequence h₁ h₂ hImageCondition κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨P, -, hDataZ, hiff⟩ := (hWeight4 _ _ D.X θ 𝒰 _ s2).2 (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨theta_mem_projective_cone, hy1, hSpec⟩
  obtain ⟨j, t1, t2, R, hRPos6, hR⟩ := exists_coordinate_projection_on_chart k1_2 k2 tensor2 f2 hB.model hW hW' s2 ⟨hy1, hSpec⟩ ny
  generalize Siegel2.F.dim D.X (Siegel2.F.coordForm θ) W = d at j t1 t2 R hRPos6 hR ⊢
  have hxp : ∀ v, U.x v = ratioCoords2 θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  obtain ⟨w0, σ, b⟩ : ∃ (w0 : Fin d → ℂ) (σ : (Fin d → ℂ) → Fin c.N → ℂ), ∀ᶠ w in 𝓝 w0, AnalyticAt ℂ σ w ∧ σ w ∈ c.Ω ∧
      c.pt (σ w) ∈ W ∩ nonvanishingLocus D.X θ 𝒰 ∧ Siegel2.F.embed2 θ c₀ (c.pt (σ w)) ∘ j = w := by
    obtain ⟨w0, σ, b⟩ := exists_analytic_section_of_projection hAnalyticInput3 f1 hCombined3 U (P := P) (fun z hz => by
      obtain ⟨x, h, rfl⟩ := hDataZ hz
      exact ⟨c.cd x, hUSpec ▸ ⟨(c.bij.2 x h.1).1, by rwa [Set.mem_preimage, (c.bij.2 x h.1).2.1]⟩,
        by rw [hxp, (c.bij.2 x h.1).2.1]⟩) (some ∘ j) (fun R h => t1 R fun x a => h (ratioCoords2 θ c₀ 𝒰 x) ((hiff x a.2).2 a.1)) fun o =>
      (t2 o).imp fun _ h => ⟨h.1, fun z hz => by
        obtain ⟨x, k, rfl⟩ := hDataZ hz
        exact h.2 x ⟨(hiff x k).1 hz, k⟩⟩
    refine ⟨w0, σ, b.mono fun w h => ?_⟩
    have k := hUSpec.subset h.2.1
    rw [hxp] at h
    exact ⟨h.1, k.1, ⟨(hiff _ k.2).1 h.2.2.1, k.2⟩, h.2.2.2⟩
  have : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (IntGL D.n) := Units.val_injective.countable
  obtain ⟨w, γ, hWidthBound, periodVector3⟩ := exists_generic_point_in_closed_piece b (f := fun w => c.pt (σ w)) (S := fun γ : D.level2 M => {x | act2 γ.1⁻¹ x - y ∈ project2 V})
    (fun γ => (project2 V).closed_of_finiteDimensional.preimage ((continuous_const.matrix_mulVec continuous_id).sub
      continuous_const)) (fun w h => ⟨(c.hAnalytic2.1 _ h.2.1).continuousAt.comp h.1.continuousAt, by
        obtain ⟨γ, k, x, m, e⟩ := hRest h.2.2.1.1
        exact ⟨⟨γ, k⟩, by rw [Set.mem_setOf_eq, e, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]; exact m.2⟩⟩) hRPos6
  have cube_apply_eq_zero := periodVector3.self_of_nhds.1
  have ev := (show Tendsto (w + ·) (𝓝 0) (𝓝 w) from (continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually periodVector3
  obtain ⟨A, hA⟩ := c'.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c'.op.2.2.2.1)
  have hBij := fun v h => c'.bij.2 _ (c.bij.1 v h).1
  refine ⟨γ, γ.2, j, fun τ => c'.cd (c.pt (σ (w + τ))), (((A ∘ₗ c.B.mulVecLin).toContinuousLinearMap.analyticAt _).comp
    (AnalyticAt.comp_of_eq (f := (w + ·)) cube_apply_eq_zero.1 (analyticAt_const.add analyticAt_id) (add_zero w))).congr
    (ev.mono fun τ h => ?_), ?_⟩
  · exact (congrArg A ((hBij _ h.1.2.1).2.2.trans (c.co h.1.2.1)).symm).trans (LinearMap.congr_fun hA _)
  simp only [add_zero, (hBij _ cube_apply_eq_zero.2.1).2.1]
  refine ⟨(hBij _ cube_apply_eq_zero.2.1).1, fun k => hWidthBound (cube_apply_eq_zero.2.2.2 ▸ hR _ cube_apply_eq_zero.2.2.1 k), ev.mono fun τ h => ?_⟩
  rw [(hBij _ h.1.2.1).2.1]
  exact ⟨⟨h.1.2.2.1.1, _, ⟨PrimeFiltrationFamily.arithmetic_action_mem_domain (HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (inv_mem γ.2)) h.1.2.2.1.2.1, h.2⟩, by
    rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, mul_inv_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]⟩, fun i => (congrFun h.1.2.2.2 i).trans
      (congrArg (· + τ i) (congrFun cube_apply_eq_zero.2.2.2 i).symm)⟩

end PureShimura2.FunctionalTranscendence
