/- Reading edition
Proves analytic curve selection. If analytic functions vanish together near the origin at
points where h is nonzero, an analytic arc through zero lies in their zero set but avoids
h's vanishing. The proof inducts on dimension with ultrafilter germs.
-/

import P.AdditionalResults.W.WeierstrassDivisionForAnalyticGerms

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace GrowthBounds.C
open Filter Topology Polynomial

section
variable {R K : Type} [CommRing R] [Field K] (φ : R →+* K) {η : K}

theorem exists_minimal_polynomial (h : φ.IsIntegralElem η) : ∃ Q : R[X], Q.map φ ≠ 0 ∧ Q.eval₂ φ η = 0 ∧ 0 < Q.natDegree ∧
    ∀ G : R[X], G.natDegree < Q.natDegree → G.eval₂ φ η = 0 → G.map φ = 0 := by
  obtain ⟨P, h1, h2⟩ := h
  obtain ⟨Q, ⟨cartanForm_map_one, complement_mul_add⟩, hMinimal11⟩ := (measure natDegree).wf.has_min {G : R[X] | G.map φ ≠ 0 ∧ G.eval₂ φ η = 0}
    ⟨P, (h1.map φ).ne_zero, h2⟩
  refine ⟨Q, cartanForm_map_one, complement_mul_add, Nat.pos_of_ne_zero fun e => cartanForm_map_one ?_, fun G a b => by_contra fun c => hMinimal11 G ⟨c, b⟩ a⟩
  rw [eq_C_of_natDegree_eq_zero e] at complement_mul_add ⊢
  rw [map_C, (eval₂_C _ _).symm.trans complement_mul_add, C_0]

theorem curve_valuation_ratio_cases (h : φ.IsIntegralElem η) {H : R[X]} (hH : H.eval₂ φ η ≠ 0) : ∃ (Q : R[X]) (t : R), 0 < Q.natDegree ∧
    φ (Q.leadingCoeff * t) ≠ 0 ∧ ∀ (L : Type) [Field L] (ψ : R →+* L), (∀ a, φ a = 0 → ψ a = 0) →
      ψ (Q.leadingCoeff * t) ≠ 0 → ∀ θ, Q.eval₂ ψ θ = 0 →
        (∀ G : R[X], G.eval₂ φ η = 0 → G.eval₂ ψ θ = 0) ∧ H.eval₂ ψ θ ≠ 0 := by
  obtain ⟨Q, cartanForm_map_one, complement_mul_add, hMinimal11, hQEvalSpec⟩ := exists_minimal_polynomial φ h
  obtain ⟨T, t1, t2, hTRelation, hTEvalSpec⟩ := exists_minimal_polynomial φ (η := H.eval₂ φ η) (by
    let _ := φ.toAlgebra
    exact IsIntegral.of_mem_of_fg _ (IsIntegral.fg_adjoin_singleton h) _ (aeval_mem_adjoin_singleton R η))
  refine ⟨Q, T.coeff 0, hMinimal11, ?_, fun L _ ψ h1 h2 θ h3 => ?_⟩
  · rw [map_mul]
    refine mul_ne_zero (fun e => cartanForm_map_one ?_) fun e => t1 ?_
    · rw [← Q.eraseLead_add_C_mul_X_pow] at complement_mul_add ⊢
      rw [eval₂_add, eval₂_mul, eval₂_C, e, zero_mul, add_zero] at complement_mul_add
      rw [Polynomial.map_add, Polynomial.map_mul, map_C, e, C_0, zero_mul, add_zero]
      exact hQEvalSpec _ ((eraseLead_natDegree_le Q).trans_lt (by omega)) complement_mul_add
    · rw [← divX_mul_X_add T] at t2 ⊢
      simpa [e] using hTEvalSpec _ (natDegree_divX_eq_natDegree_tsub_one.trans_lt (by omega)) (by simpa [e, hH] using t2)
  rw [map_mul, mul_ne_zero_iff] at h2
  have key : ∀ n, ∀ G : R[X], G.natDegree = n → G.eval₂ φ η = 0 → G.eval₂ ψ θ = 0 := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro G a b
    rcases lt_or_ge G.natDegree Q.natDegree with l | l
    · rw [← eval_map, show G.map ψ = 0 from Polynomial.ext fun i => by
        simpa using h1 _ (by simpa using congrArg (coeff · i) (hQEvalSpec G l b)), eval_zero]
    simpa [cancelLeads, h3, h2.1, Nat.sub_eq_zero_of_le l] using ih _ ((
      natDegree_cancelLeads_lt_of_natDegree_le_natDegree l (hMinimal11.trans_le l)).trans_eq a) _ rfl (by simp [cancelLeads, complement_mul_add, b])
  refine ⟨fun G => key _ G rfl, fun e => h2.2 ?_⟩
  have := key _ (T.comp H) rfl (by rwa [eval₂_comp])
  rwa [eval₂_comp, e, eval₂_at_zero] at this

end

variable {E F α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {U : Ultrafilter α}

variable (U) in
def hgZero2 (x : α → E) : EntrywiseAnalyticAt E →+* Germ (U : Filter α) ℂ := (Germ.coeRingHom _).comp (Pi.ringHom fun a => evaluate4 (x a))

theorem germ_eq_zero_iff_eventually {x : α → E} {f : EntrywiseAnalyticAt E} : hgZero2 U x f = 0 ↔ ∀ᶠ a in U, evaluate4 (x a) f = 0 := Germ.coe_eq

theorem eval2_germ_eq_zero_iff_eventually {x : α → E} {y : α → ℂ} {W : (EntrywiseAnalyticAt E)[X]} :
    W.eval₂ (hgZero2 U x) (Germ.coeRingHom _ y) = 0 ↔ ∀ᶠ a in U, W.eval₂ (evaluate4 (x a)) (y a) = 0 := by
  rw [hgZero2, ← hom_eval₂]
  exact Germ.coe_eq.trans (eventually_congr (.of_forall fun a => Eq.congr_left
    (hom_eval₂ W _ (Pi.evalRingHom (fun _ => ℂ) a) y)))

variable (U) in
def HasSeparatingAnalyticArc (x : α → E) (h : EntrywiseAnalyticAt E) : Prop := ∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
  (∀ f : EntrywiseAnalyticAt E, hgZero2 U x f = 0 → ∀ᶠ s in 𝓝 0, evaluate4 (γ s) f = 0) ∧ ¬ ∀ᶠ s in 𝓝 0, evaluate4 (γ s) h = 0

variable (U E) in
def NonzeroGermCondition : Prop := ∀ (x : α → E) (h : EntrywiseAnalyticAt E), Tendsto x U (𝓝 0) → hgZero2 U x h ≠ 0 → HasSeparatingAnalyticArc U x h

theorem HasSeparatingAnalyticArc.pull {A : E → F} (h1 : AnalyticAt ℂ A 0) (h0 : A 0 = 0) {x : α → E} {h : EntrywiseAnalyticAt F}
    (H : HasSeparatingAnalyticArc U x (compGerm h1 h0 h)) : HasSeparatingAnalyticArc U (A ∘ x) h :=
  let ⟨γ, a, b, c, d⟩ := H
  ⟨A ∘ γ, h1.comp_of_eq a b, (congrArg A b).trans h0, fun f hf => c (compGerm h1 h0 f) hf, d⟩

variable {Y : Type} [Fintype Y]

theorem reg2 (wd : hKDLeW) (ih : NonzeroGermCondition (Y → ℂ) U) {x : α → Option Y → ℂ} {h P : EntrywiseAnalyticAt (Option Y → ℂ)} (hx : Tendsto x U (𝓝 0))
    (hh : hgZero2 U x h ≠ 0) (p1 : hgZero2 U x P = 0) (p2 : ¬ ∀ᶠ u in 𝓝 0, P.1 (fun o => o.elim u fun _ => 0) = 0) :
    HasSeparatingAnalyticArc U x h := by
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.1 (analyticOrderAt_eq_top.not.2 p2)
  choose q W cartanForm_map_one _ complement_mul_add using fun f : EntrywiseAnalyticAt (Option Y → ℂ) => exists_weierstrass_div wd P.2 hμ.symm f.2
  obtain ⟨q0, hQBaseSpec, hQBaseCondition, hQBaseRelation, hQBaseBound⟩ := exists_weierstrass_polynomial wd P.2 hμ.symm
  have a1 : ∀ f, (W f).eval₂ (hgZero2 U fun a y => x a (some y)) (Germ.coeRingHom _ fun a => x a none) = 0 ↔ hgZero2 U x f = 0 :=
    fun f => eval2_germ_eq_zero_iff_eventually.trans ((eventually_congr (((hx.eventually (complement_mul_add f)).and (germ_eq_zero_iff_eventually.1 p1)).mono fun a e =>
      Eq.congr_left ((e.1.trans (by rw [show P.1 (x a) = 0 from e.2, mul_zero, zero_add])).symm))).trans germ_eq_zero_iff_eventually.symm)
  have a2 := eval2_germ_eq_zero_iff_eventually.2 (((hx.eventually hQBaseBound).and (germ_eq_zero_iff_eventually.1 p1)).mono fun a e => e.1.2.trans (mul_eq_zero_of_right _ e.2))
  obtain ⟨Q, t, a3, hInductionInput, hQConclusion⟩ := curve_valuation_ratio_cases _ ⟨hQBaseSpec, hQBaseCondition, a2⟩ ((a1 h).not.2 hh)
  obtain ⟨γ, g1, g2, hGammaRelation, hGammaConclusion⟩ := ih _ _ (tendsto_pi_nhds.2 fun y => tendsto_pi_nhds.1 hx (some y)) hInductionInput
  obtain ⟨V, hV⟩ := Ultrafilter.exists_le (𝓝[≠] (0 : ℂ))
  have hV' := hV.trans nhdsWithin_le_nhds
  have hAnalyticPow : ∀ e ≠ 0, AnalyticAt ℂ (fun s => γ (s ^ e)) 0 ∧ γ (0 ^ e) = 0 ∧
      ∀ᶠ s in V, evaluate4 (γ (s ^ e)) (Q.leadingCoeff * t) ≠ 0 := fun e he =>
    ⟨g1.comp_of_eq (analyticAt_pow_id e) (zero_pow he), by rwa [zero_pow he], (((tendsto_nhdsWithin_iff (s := {0}ᶜ)).2 ⟨(first_supplement_of_conjugation (analyticAt_pow_id e)
      (zero_pow he)).mono_left hV', (eventually_mem_nhdsWithin.filter_mono hV).mono fun s => pow_ne_zero e⟩).eventually
        ((analyticAt_evalGerm_comp _ g1 g2).eventually_eq_zero_or_eventually_ne_zero.resolve_left hGammaConclusion))⟩
  have key := fun e he (θ : ℂ → ℂ) hθ => hQConclusion _ (hgZero2 V fun s => γ (s ^ e)) (fun f hf => germ_eq_zero_iff_eventually.2 (((first_supplement_of_conjugation (analyticAt_pow_id e)
    (zero_pow he)).mono_left hV').eventually (hGammaRelation f hf))) (germ_eq_zero_iff_eventually.not.2 (Ultrafilter.eventually_not.1 (hAnalyticPow e he).2.2))
      (Germ.coeRingHom _ θ) (eval2_germ_eq_zero_iff_eventually.2 hθ)
  obtain ⟨e, r, b, e0, hEventuallyScaled, ⟨k, hkSpec, hkAux⟩, -⟩ := exists_weighted_pow_factorization (fun j => compGerm g1 g2 (Q.coeff j)) 1 (Finset.range (Q.natDegree + 1))
    (fun _ _ => one_pos) ⟨_, Finset.self_mem_range_succ _, fun c => hGammaConclusion (c.mono fun s e => mul_eq_zero_of_left e _)⟩
  obtain ⟨scaledPoly, hScaledPolyEq⟩ : ∃ G : (EntrywiseAnalyticAt ℂ)[X], G = ∑ j ∈ Finset.range (Q.natDegree + 1), C (b j) * X ^ j := ⟨_, rfl⟩
  have hEvalEq : ∀ᶠ s in 𝓝 0, ∀ z, Q.eval₂ (evaluate4 (γ (s ^ e))) z = s ^ r * scaledPoly.eval₂ (evaluate4 s) z := hEventuallyScaled.mono fun s c z => by
    rw [hScaledPolyEq, eval₂_finsetSum, eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, ← mul_assoc, ← mul_one r]
    exact congrArg (· * _) (c j hj)
  obtain ⟨θ, hθ⟩ := ((hAnalyticPow e e0).2.2.mono fun s c => IsAlgClosed.exists_root (Q.map (evaluate4 (γ (s ^ e)))) (by
    rw [degree_map_eq_of_leadingCoeff_ne_zero _ (left_ne_zero_of_mul c)]
    exact (natDegree_pos_iff_degree_pos.1 a3).ne')).choice
  simp only [IsRoot, eval_map] at hθ
  have hCoeffNormLe : ∀ᶠ s in 𝓝 0, ∀ j ∈ Finset.range μ, ‖evaluate4 (γ (s ^ e)) (hQBaseSpec.coeff j)‖ ≤ 1 :=
    (eventually_all_finset _).2 fun j hj => (analyticAt_evalGerm_comp _ (hAnalyticPow e e0).1 (hAnalyticPow e e0).2.1).continuousAt.norm.eventually_le_const (by
      beta_reduce
      rw [(hAnalyticPow e e0).2.1, ← coeff_map, hQBaseRelation]; simp [coeff_X_pow, (Finset.mem_range.1 hj).ne])
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) 2).ultrafilter_le_nhds (V.map θ) (le_principal_iff.2
    (((eval2_germ_eq_zero_iff_eventually.1 ((key e e0 θ hθ).1 hQBaseSpec a2)).and (hCoeffNormLe.filter_mono hV')).mono fun s c => by
      have m := hQBaseCondition.map (evaluate4 (γ (s ^ e)))
      have := IsRoot.norm_lt_cauchyBound m.ne_zero ((eval_map _ _).trans c.1)
      rw [cauchyBound, m.leadingCoeff, nnnorm_one, div_one, hQBaseCondition.natDegree_map, ← hQBaseCondition.natDegree_map (evaluate4 0), hQBaseRelation,
        natDegree_X_pow] at this
      exact mem_closedBall_zero_iff.2 (NNReal.coe_le_coe.2 (this.le.trans ((add_le_add (Finset.sup_le fun j hj =>
        by rw [coeff_map]; exact c.2 j hj) le_rfl).trans_eq one_add_one_eq_two)))))
  have hEvalZero : scaledPoly.eval₂ (evaluate4 0) c = 0 := tendsto_nhds_unique_of_eventuallyEq ((analyticAt_eval4 scaledPoly (a := ((0 : ℂ), c)) analyticAt_fst rfl
    analyticAt_snd).continuousAt.tendsto.comp (Tendsto.prodMk_nhds hV' hc)) tendsto_const_nhds (by
      filter_upwards [hθ, hEvalEq.filter_mono hV', eventually_mem_nhdsWithin.filter_mono hV] with s c1 c2 finiteness_branch_of_auxiliary_results
      exact (mul_eq_zero.1 ((c2 _).symm.trans c1)).resolve_left (pow_ne_zero _ finiteness_branch_of_auxiliary_results))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos (p := scaledPoly.map (evaluate4 0)) fun c => hkAux (by
    simpa [hScaledPolyEq, coeff_X_pow, Nat.lt_succ_iff.1 (Finset.mem_range.1 hkSpec)] using congrArg (coeff · k) c)).2
      ((eval_map _ _).trans hEvalZero)).ne'
  obtain ⟨e', y, e1, hySpec, y2⟩ := exists_fractional_power_root wd n scaledPoly c hn
  obtain ⟨c1, c2⟩ := key (e' * e) (mul_ne_zero e1 e0) y (((((first_supplement_of_conjugation (analyticAt_pow_id _) (zero_pow e1)).eventually hEvalEq).and
    y2).filter_mono hV').mono fun s c => by rw [pow_mul, c.1, c.2, mul_zero])
  obtain ⟨finiteness_branch_of_auxiliary_results, hExpSpec, -⟩ := hAnalyticPow _ (mul_ne_zero e1 e0)
  replace c1 := fun G hG => (analyticAt_eval4 G finiteness_branch_of_auxiliary_results hExpSpec hySpec).frequently_zero_iff_eventually_zero.1
    ((eval2_germ_eq_zero_iff_eventually.1 (c1 G hG)).frequently.filter_mono hV)
  have hCoeffEval := (c1 hQBaseSpec a2).self_of_nhds
  rw [hExpSpec, ← eval_map, hQBaseRelation, eval_pow, eval_X] at hCoeffEval
  have hZeroPoint : (fun o : Option Y => o.elim (y 0) (γ (0 ^ (e' * e)))) = 0 := funext fun o => by
    cases o; exacts [eq_zero_of_pow_eq_zero hCoeffEval, congrFun hExpSpec _]
  have hEvalEventually : ∀ f, ∀ᶠ s in 𝓝 0, evaluate4 (fun o : Option Y => o.elim (y s) (γ (s ^ (e' * e)))) f =
      (W f).eval₂ (evaluate4 (γ (s ^ (e' * e)))) (y s) := fun f => by
    filter_upwards [(first_supplement_of_conjugation (analyticAt_optionElim_pair hySpec finiteness_branch_of_auxiliary_results) hZeroPoint).eventually (hQBaseBound.and (complement_mul_add f)), c1 hQBaseSpec a2] with s d1 d2
    refine d1.2.trans ?_
    rw [(mul_eq_zero.1 (d1.1.2.symm.trans d2)).resolve_left d1.1.1, mul_zero, zero_add]; rfl
  exact ⟨_, analyticAt_optionElim_pair hySpec finiteness_branch_of_auxiliary_results, hZeroPoint, fun f hf => ((hEvalEventually f).and (c1 _ ((a1 f).2 hf))).mono fun s d => d.1.trans d.2,
    fun d => c2 (eval2_germ_eq_zero_iff_eventually.2 ((((hEvalEventually h).and d).mono fun s d => d.1.symm.trans d.2).filter_mono hV'))⟩

theorem joinedRays {f : (Option Y → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ v : Option Y → ℂ, v none ≠ 0 → ∀ᶠ u in 𝓝 (0 : ℂ), f (u • v) = 0) : ∀ᶠ w in 𝓝 0, f w = 0 := by
  obtain ⟨r, hAnalyticBall, hr⟩ := hf.exists_ball_analyticOnNhd
  have z : (fun _ : Option Y => ((r / 2 : ℝ) : ℂ)) ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff, pi_norm_const, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  refine mem_of_superset (Metric.ball_mem_nhds _ hAnalyticBall) (hr.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected z ?_)
  filter_upwards [Metric.isOpen_ball.mem_nhds z, (continuous_apply none).continuousAt.eventually_ne
    (show _ ≠ (0 : ℂ) by simpa using hAnalyticBall.ne')] with v v1 v2
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℂ) (f := fun u : ℂ => f (u • v))
    (fun u hu => (hr _ (mem_ball_zero_iff.2 (((norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _)
      (mem_closedBall_zero_iff.1 hu))).trans_lt (mem_ball_zero_iff.1 v1)))).comp_of_eq
        (analyticAt_id.smul analyticAt_const) rfl) (convex_closedBall (0 : ℂ) 1).isPreconnected (by simp) (h v v2)
    (show (1 : ℂ) ∈ _ by simp)
  simpa using this

theorem degreeBlock (wd : hKDLeW) (κ : Type) [Fintype κ] : NonzeroGermCondition (κ → ℂ) U := by
  refine Fintype.induction_empty_option (P := fun κ _ => NonzeroGermCondition (κ → ℂ) U) (fun A B _ e ih x h hx hh => ?_)
    (fun x h hx hh => ?_) (fun Y _ ih x h hx hh => ?_) κ
  · let _ := Fintype.ofEquiv B e.symm
    obtain ⟨x, rfl⟩ : ∃ x' : α → A → ℂ, (fun w b => w (e.symm b)) ∘ x' = x := ⟨fun a i => x a (e i), by ext; simp⟩
    exact HasSeparatingAnalyticArc.pull (A := fun (w : A → ℂ) b => w (e.symm b))
      (analyticAt_pi_iff.2 fun b => analyticAt_pi_iff.1 analyticAt_id (e.symm b)) rfl (ih _ _
      (tendsto_pi_nhds.2 fun i => by simpa using tendsto_pi_nhds.1 hx (e i)) hh)
  · obtain rfl : x = fun _ => 0 := Subsingleton.elim _ _
    exact ⟨fun _ => 0, analyticAt_const, rfl, fun f hf => by simpa using germ_eq_zero_iff_eventually.1 hf, by simpa using germ_eq_zero_iff_eventually.not.1 hh⟩
  by_cases H : ∀ f, hgZero2 U x f = 0 → ∀ v : Option Y → ℂ, v none ≠ 0 → ∀ᶠ u in 𝓝 (0 : ℂ), f.1 (u • v) = 0
  · obtain ⟨v, hvFails⟩ := not_forall.1 fun c => hh (germ_eq_zero_iff_eventually.2 (hx.eventually (joinedRays h.2 c)))
    exact ⟨(· • v), analyticAt_id.smul analyticAt_const, zero_smul _ _, fun f hf => H f hf v (of_not_imp hvFails),
      not_of_not_imp hvFails⟩
  simp only [not_forall] at H
  obtain ⟨P, p1, v, v0, p2⟩ := H
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : Option Y → ℂ))) o
  have t := tendsto_pi_nhds.1 hx
  obtain ⟨x, rfl, hx'⟩ : ∃ x' : α → Option Y → ℂ, (fun w (o : Option Y) => o.elim (w none * v none) fun y =>
      w (some y) + w none * v (some y)) ∘ x' = x ∧ Tendsto x' U (𝓝 0) :=
    ⟨fun a o => o.elim (x a none / v none) fun y => x a (some y) - x a none / v none * v (some y), by
      ext a o; cases o <;> simp [v0], tendsto_pi_nhds.2 fun o => by
        cases o
        exacts [by simpa using (t none).div_const _, by simpa using (t _).sub (((t none).div_const _).mul_const _)]⟩
  have a1 := analyticAt_optionElim_pair ((c none).mul (analyticAt_const (v := v none))) (analyticAt_pi_iff.2 fun y =>
    (c (some y)).add ((c none).mul (analyticAt_const (v := v (some y)))))
  refine .pull a1 ?a (reg2 wd ih (P := compGerm a1 ?a P) hx' hh p1 fun d => p2 (d.mono fun u e => Eq.trans
    (congrArg P.1 (funext fun o => ?_)) e))
  · ext o; cases o <;> simp
  · cases o <;> simp

theorem exists_analytic_curve_selection (wd : hKDLeW) (κ ι : Type) [Fintype κ] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ)
    (h1 : ∀ i, AnalyticAt ℂ (f i) 0) (h2 : AnalyticAt ℂ h 0) (h3 : ∃ᶠ x in nhds 0, h x ≠ 0 ∧ ∀ i, f i x = 0) :
    ∃ γ : ℂ → κ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
      (∀ i, ∀ᶠ s in nhds 0, f i (γ s) = 0) ∧ ¬ ∀ᶠ s in nhds 0, h (γ s) = 0 := by
  have := frequently_iff_neBot.1 h3
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (𝓝 0 ⊓ 𝓟 {x | h x ≠ 0 ∧ ∀ i, f i x = 0})
  have h4 : ∀ᶠ x in U, h x ≠ 0 ∧ ∀ i, f i x = 0 := le_principal_iff.1 (hU.trans inf_le_right)
  obtain ⟨γ, a, b, c, d⟩ := degreeBlock (U := U) wd κ id ⟨h, h2⟩ (hU.trans inf_le_left)
    (germ_eq_zero_iff_eventually.not.2 (Ultrafilter.eventually_not.1 (h4.mono fun _ => And.left)))
  exact ⟨γ, a, b, fun i => c ⟨f i, h1 i⟩ (germ_eq_zero_iff_eventually.2 (h4.mono fun _ e => e.2 i)), d⟩

end GrowthBounds.C
