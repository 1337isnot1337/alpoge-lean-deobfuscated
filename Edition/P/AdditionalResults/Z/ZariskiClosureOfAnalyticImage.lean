/- Reading edition
Studies the image of an injective-derivative analytic map on a connected open set. Shows
that points satisfying every polynomial vanishing on the image lie in its closure, using
polynomial certificates and local surjectivity.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PrimeIdealRelationsAndValuations
import P.AdditionalResults.N.NormalizationAndComplexSpecialization
import P.AdditionalResults.A.AnalyticConeAndPolynomialRoots
import P.AdditionalResults.C.ConnectednessOfIrreducibleRootLoci

open MvPolynomial Transcendence.K Filter Topology
namespace diagonalEqualizer.K.IsFormulaDefinable

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι κ : Type}
  [Fintype ι] [Fintype κ] {U : Set E} {f : E → ι → ℂ}

theorem eventually_mem_image_of_analytic_zero (hκ : Fintype.card κ ≤ Module.finrank ℂ E) {u : E} (hEventuallyU : ∀ᶠ w in 𝓝 u, w ∈ U) (hAnalytic57 : AnalyticAt ℂ f u)
    (hFderivInj : Function.Injective (fderiv ℂ f u))
    {Ψ : (ι → ℂ) → (κ → ℂ) × ℂ} (hΨ : AnalyticAt ℂ Ψ (f u)) {q : (κ → ℂ) × ℂ → ℂ}
    (hq : AnalyticAt ℂ q (Ψ (f u))) (hq' : fderiv ℂ q (Ψ (f u)) (0, 1) ≠ 0)
    {Φ : (κ → ℂ) × ℂ → ι → ℂ} (hΦ : DifferentiableAt ℂ Φ (Ψ (f u)))
    (h₁ : ∀ z ∈ f '' U, q (Ψ z) = 0) (h₂ : ∀ᶠ z in 𝓝 (f u), z ∈ f '' U → Φ (Ψ z) = z) :
    ∀ᶠ p in 𝓝 (Ψ (f u)), q p = 0 → ∃ z ∈ f '' U, Ψ z = p := by
  have := FiniteDimensional.complete ℂ E
  have hAnalytic : AnalyticAt ℂ (fun w => Ψ (f w)) u := hΨ.comp hAnalytic57
  have hStrictDeriv := hAnalytic.hasStrictFDerivAt
  generalize fderiv ℂ (fun w => Ψ (f w)) u = Γ' at hStrictDeriv
  have sq := hq.hasStrictFDerivAt
  generalize fderiv ℂ q (Ψ (f u)) = q' at sq hq'
  have lin : ∀ η : ℂ, q' (0, η) = η * q' (0, 1) := fun η => by
    rw [← smul_eq_mul, ← map_smul]
    simp
  have e1 : q'.comp Γ' = 0 := (sq.hasFDerivAt.comp u hStrictDeriv.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℂ) u).congr_of_eventuallyEq (hEventuallyU.mono fun w hw => h₁ _ ⟨_, hw, rfl⟩))
  have e2 := (hΦ.hasFDerivAt.comp u hStrictDeriv.hasFDerivAt).unique (hAnalytic57.differentiableAt.hasFDerivAt.congr_of_eventuallyEq (by
    filter_upwards [hEventuallyU, hAnalytic57.continuousAt.eventually h₂] with w a b
    exact b ⟨_, a, rfl⟩))
  have inj : Function.Injective ((ContinuousLinearMap.fst ℂ _ _).comp Γ').toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro t e
    have k : Γ' t = (0, (Γ' t).2) := Prod.ext e rfl
    have hCoordEq26 := DFunLike.congr_fun e1 t
    rw [ContinuousLinearMap.comp_apply, k, lin] at hCoordEq26
    rw [(mul_eq_zero.1 hCoordEq26).resolve_right hq'] at k
    have hApply := DFunLike.congr_fun e2 t
    rw [ContinuousLinearMap.comp_apply, k, Prod.mk_zero_zero, map_zero] at hApply
    exact hFderivInj (hApply.symm.trans (map_zero _).symm)
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective inj) (by simpa using hκ))).1 inj
  have op := ((ContinuousLinearMap.fst ℂ _ _).hasStrictFDerivAt.comp u hStrictDeriv).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 sj)
  have lo := sq.isLittleO.def (half_pos (norm_pos_iff.2 hq'))
  rw [nhds_prod_eq, eventually_prod_iff] at lo
  obtain ⟨pa, a, pb, b, lo⟩ := lo
  have W := image_mem_map (m := fun w => (Ψ (f w)).1) (hEventuallyU.and (hAnalytic.continuousAt.eventually b))
  filter_upwards [a, continuousAt_fst.eventually (op.ge W)] with p p1 ⟨w, ⟨hMem115, hNotMemRange⟩, e⟩ p0
  refine ⟨_, ⟨_, hMem115, rfl⟩, ?_⟩
  have k := lo p1 hNotMemRange
  have z := h₁ _ ⟨_, hMem115, rfl⟩
  generalize Ψ (f w) = p' at k e z
  have hCoordEq26 : p - p' = (0, p.2 - p'.2) := Prod.ext (sub_eq_zero.2 e.symm) rfl
  simp only [p0, z, hCoordEq26] at k
  rw [lin, sub_self, zero_sub, norm_neg, norm_mul, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] at k
  refine Prod.ext e (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)).symm
  nlinarith [norm_pos_iff.2 hq', norm_nonneg (p.2 - p'.2)]

theorem exists_polynomial_certificate (o : IsOpen U) (hAnalytic2 : AnalyticOnNhd ℂ f U)
    (hFderivInj : ∀ u ∈ U, Function.Injective (fderiv ℂ f u)) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ f '' U, eval z P = 0) {x : MvPolynomial ι ℂ} (x₀ : x ∉ I)
    (hc : ∀ z ∈ closure (f '' U), eval z x ≠ 0 → z ∈ f '' U) {s : ℕ}
    (hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E)
    {y : Fin s → MvPolynomial ι ℂ} (hy : IsNoetherNormalization I y) : ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ f '' U := by
  obtain ⟨d1, d2, ⟨g, d3⟩, hyProp⟩ := hy
  have hVanish52 : ∀ z ∈ f '' U, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, hMonic65, hQNeZero, hRootOf, hLift52⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := exists_separable_specialization_bound hMonic65 hQNeZero
  obtain ⟨D₂, D2, hD2Spec⟩ := hyProp x x₀
  choose D₃ G hDThreeNe hG using fun i => d3 (X i)
  obtain ⟨D, hD⟩ : ∃ D, D = D₁ * D₂ * ∏ i, D₃ i := ⟨_, rfl⟩
  have hDNeZero7 : D ≠ 0 := hD ▸ mul_ne_zero (mul_ne_zero D1 D2) (Finset.prod_ne_zero_iff.2 fun i _ => hDThreeNe i)
  have fac : ∀ η, eval η D ≠ 0 → eval η D₁ ≠ 0 ∧ eval η D₂ ≠ 0 ∧ ∀ i, eval η (D₃ i) ≠ 0 :=
    fun η e => by
      rw [hD, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff] at e
      exact ⟨e.1.1, e.1.2, fun i => e.2 i (Finset.mem_univ i)⟩
  let Ψ : (ι → ℂ) → (Fin s → ℂ) × ℂ := fun z => (fun j => eval z (y j), eval z g)
  let Φ : (Fin s → ℂ) × ℂ → ι → ℂ := fun p i => (G i).eval₂ (eval p.1) p.2 / eval p.1 (D₃ i)
  have hPsiAnalytic2 : ∀ z, AnalyticAt ℂ Ψ z := fun z =>
    (analyticAt_pi_iff.2 fun j => analyticAt_mvPolynomial_eval (y j) z).prod (analyticAt_mvPolynomial_eval g z)
  have hEvalAnalytic : ∀ (D : MvPolynomial (Fin s) ℂ) (p : (Fin s → ℂ) × ℂ),
    AnalyticAt ℂ (fun p : (Fin s → ℂ) × ℂ => eval p.1 D) p := fun D p =>
      (analyticAt_mvPolynomial_eval D _).comp analyticAt_fst
  have hPhiAnalytic : ∀ p, eval p.1 D ≠ 0 → AnalyticAt ℂ Φ p := fun p e =>
    analyticAt_pi_iff.2 fun i => (analyticAt_specialized_eval (G i) p).div (hEvalAnalytic _ p) ((fac _ e).2.2 i)
  have inv : ∀ z, (∀ P ∈ I, eval z P = 0) → eval (Ψ z).1 D ≠ 0 → Φ (Ψ z) = z := fun z hz e =>
    _root_.funext fun i => by
      have := hG i z hz
      rw [eval_X] at this
      exact (div_eq_iff ((fac _ e).2.2 i)).2 (this.symm.trans (mul_comm _ _))
  have pc := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_regular_roots hMonic65 hQNeZero (D := D) fun η e => sp _ (fac η e).1)
  have cl : IsClopen {p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} |
      Φ p.1 ∈ f '' U} := by
    have height_bound_of_offdiag : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (hPhiAnalytic p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨isClosed_of_closure_subset ?_, isOpen_iff_mem_nhds.2 ?_⟩
    · rintro ⟨p, p1, p2⟩ hp
      refine hc _ (height_bound_of_offdiag.closure_preimage_subset (f '' U) hp) fun e => ?_
      obtain ⟨z, hzMem14, hMulVec8, hLiftEq28⟩ := hLift52 _ _ p2
      obtain rfl : Ψ z = p := Prod.ext hMulVec8 hLiftEq28
      exact (fac _ p1).2.1 (hD2Spec z hzMem14 (inv z hzMem14 p1 ▸ e))
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, hzMem14, hMulVec8, hLiftEq28⟩ := hLift52 _ _ p2
    obtain rfl : Ψ z = p := Prod.ext hMulVec8 hLiftEq28
    obtain ⟨u, hu, rfl⟩ : z ∈ f '' U := inv z hzMem14 p1 ▸ hp
    have := eventually_mem_image_of_analytic_zero hs (o.mem_nhds hu) (hAnalytic2 u hu) (hFderivInj u hu) (hPsiAnalytic2 _) (analyticAt_specialized_eval Q _) (by
      rw [fderiv_specialized_eval_vertical]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (hPhiAnalytic _ p1).differentiableAt
      (fun z hz => hRootOf z (hVanish52 z hz)) (by
        filter_upwards [((hEvalAnalytic D _).comp (hPsiAnalytic2 _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (hVanish52 z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, hzMem14, hMulVec8⟩ := hp p.2.2
    show Φ p.1 ∈ f '' U
    rwa [← hMulVec8, inv z (hVanish52 z hzMem14) (hMulVec8 ▸ p.2.1)]
  refine ⟨D, hDNeZero7, fun z hz e => ?_⟩
  have ne : ∃ z ∈ f '' U, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact hDNeZero7 (d1 D ((hI _).2 fun z hz => (eval_aeval_eq_eval2 y z D).trans (c z hz)))
  obtain ⟨z₀, hzMem14, hMulVec8⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, hMulVec8, hRootOf z₀ (hVanish52 z₀ hzMem14)⟩, by
    show Φ (Ψ z₀) ∈ f '' U
    rwa [inv z₀ (hVanish52 z₀ hzMem14) hMulVec8]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, hRootOf z hz⟩

theorem exists_defining_polynomials (o : IsOpen U) (c : IsPreconnected U) (hAnalytic2 : AnalyticOnNhd ℂ f U)
    (hFderivInj : ∀ u ∈ U, Function.Injective (fderiv ℂ f u))
    (dim : ∀ y : Fin (Module.finrank ℂ E + 1) → ι, ∃ P, P ≠ 0 ∧ ∀ u ∈ U, eval (f u) (rename y P) = 0)
    {x : MvPolynomial ι ℂ} (x₀ : ∃ u ∈ U, eval (f u) x ≠ 0)
    (cl : ∀ z ∈ closure (f '' U), eval z x ≠ 0 → z ∈ f '' U) {v : ι → ℂ}
    (h : ∀ P, (∀ u ∈ U, eval (f u) P = 0) → eval v P = 0) : v ∈ closure (f '' U) := by
  classical
  obtain ⟨u₀, hu0Mem, x₁⟩ := x₀
  obtain ⟨I, hIProp, hI⟩ := ThetaFunctions.PolynomialRelations.exists_prime_vanishing_ideal o c ⟨u₀, hu0Mem⟩ hAnalytic2
  have hEvalZero : ∀ P ∈ I, eval v P = 0 := fun P hP => h P ((hI P).1 hP)
  have hVanish52 : ∀ z ∈ closure (f '' U), ∀ P ∈ I, eval z P = 0 := fun z hz P hP =>
    closure_minimal (t := {z | eval z P = 0}) (Set.forall_mem_image.2 ((hI P).1 hP))
      (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const) hz
  obtain ⟨s, y, hy⟩ := exists_normalization_of_prime I
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E := by
    obtain ⟨s', y', -, a, b⟩ := ThetaFunctions.PolynomialRelations.exists_maximal_indep_coords_mod_prime hIProp
    rw [Fintype.card_fin]
    refine le_trans (b := s') (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
    · obtain ⟨Q, q₀, q⟩ := b fun j => y (Fin.castLE l j)
      refine q₀ (rename_injective _ (Fin.castLE_injective l) ((hy.1 _ ?_).trans (map_zero _).symm))
      rwa [aeval_rename]
    · obtain ⟨Q, q₀, q⟩ := dim (y' ∘ Fin.castLE l)
      refine q₀ (rename_injective _ (Fin.castLE_injective l) ((a _ ?_).trans (map_zero _).symm))
      rw [rename_rename]
      exact (hI _).2 q
  obtain ⟨D, hDNeZero7, hD⟩ := exists_polynomial_certificate o hAnalytic2 hFderivInj (fun P => (hI P).trans (by simp))
    (fun e => x₁ ((hI x).1 e u₀ hu0Mem)) cl hs hy
  clear c
  obtain ⟨evalVec, hη⟩ : ∃ evalVec, evalVec = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q hMonic65 _ hRootOf hLift52 using hy.2.1
  have hEvalCont : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (closure (f '' U) ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall evalVec 1}) := by
    choose C hC using fun i => uniform_root_bound_on_closedBall (hMonic65 (X i)) evalVec
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      (isClosed_closure.inter (Metric.isClosed_closedBall.preimage hEvalCont)) fun z hz i _ => ?_
    have := hRootOf (X i) z (hVanish52 z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ closure (f '' U), (fun j => eval z (y j)) = evalVec ∧ eval z g = eval v g := fun g => by
    obtain ⟨z, hz, e⟩ := (cp.image (hEvalCont.prodMk (MvPolynomial.continuous_eval g))).isClosed.closure_subset
      (a := (evalVec, eval v g)) (Metric.mem_closure_iff.2 fun ε hε => by
        have δ0 : 0 < min ε 1 := lt_min hε one_pos
        have height_bound_of_offdiag : ContinuousAt (fun η : Fin s → ℂ => ‖(Q g).eval₂ (eval η) (eval v g)‖) evalVec :=
          ((analyticAt_specialized_eval (Q g) (evalVec, eval v g)).continuousAt.comp_of_eq
            (continuous_id.prodMk continuous_const).continuousAt rfl).norm
        obtain ⟨η, a, b, c⟩ := ((frequently_eval_ne_zero hDNeZero7 evalVec).and_eventually (Eventually.and
          (show ∀ᶠ η in 𝓝 evalVec, η ∈ Metric.ball evalVec (min ε 1) from Metric.ball_mem_nhds evalVec δ0) (height_bound_of_offdiag.eventually_lt_const (u := min ε 1 ^ (Q g).natDegree) (by
            beta_reduce
            rw [hη, hRootOf g v hEvalZero, norm_zero]; positivity)))).exists
        obtain ⟨r, r1, r2⟩ := exists_nearby_root_of_small_eval ((hMonic65 g).map (eval η)) (t := eval v g) δ0.le
          (by rwa [Polynomial.eval_map, (hMonic65 g).natDegree_map])
        obtain ⟨z, hzMem14, rfl, rfl⟩ := hLift52 g η r ((Polynomial.eval_map _ _).symm.trans r1)
        refine ⟨_, ⟨z, ⟨subset_closure (hD z hzMem14 a), (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm evalVec, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ closure (f '' U) | (fun j => eval z (y j)) = evalVec}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval evalVec)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := hRootOf (X i) z (hVanish52 z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((hMonic65 _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ closure (f '' U))
  choose i hi using ne
  obtain ⟨z, hzMem14, hMulVec8, hLiftEq28⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨hzMem14, hMulVec8⟩⟩)
    (by simp)] at hLiftEq28
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) hLiftEq28.symm

end diagonalEqualizer.K.IsFormulaDefinable
