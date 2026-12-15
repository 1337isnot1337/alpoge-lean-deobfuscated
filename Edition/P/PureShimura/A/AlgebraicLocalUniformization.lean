/- Reading edition
Proves local analytic parametrization of the variety cut out by an algebraically
independent transcendence basis. It uses minimal relations with nonvanishing derivative
and the fact that the germ ring has no zero divisors.
-/

import P.PureShimura.A.AlgebraicDefiningIdealFacts
import P.Siegel.A.AnalyticInverseAndImplicitRoots
import P.Siegel.T.TranscendenceDegreeDependence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.A
open MvPolynomial hiding funext
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul map_sub
open Topology
open Siegel2.F (AlgNumbers definingIdealOver)
variable {κ σ : Type} {η y : κ → ℂ} {P : Ideal (MvPolynomial κ ℂ)} {a h : MvPolynomial κ ℂ}

open Siegel2.AnalyticUniformization (polyEvalAt)
theorem eventually_zero_of_mul_eventually_zero2 {s : ℕ} {f g : smallCols s → ℂ} {w : smallCols s} (a : AnalyticAt ℂ f w) (b : AnalyticAt ℂ g w)
    (h : ∀ᶠ x in 𝓝 w, f x * g x = 0) : (∀ᶠ x in 𝓝 w, f x = 0) ∨ ∀ᶠ x in 𝓝 w, g x = 0 := by
  obtain ⟨r, hrPos, hr⟩ := Metric.eventually_nhds_iff_ball.1 (a.eventually_analyticAt.and
    (b.eventually_analyticAt.and h.eventually_nhds))
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨p, p1, p2⟩ := ((not_eventually.1 n).and_eventually (Metric.ball_mem_nhds w hrPos)).exists
  exact mem_of_superset (Metric.ball_mem_nhds w hrPos) fun x c => AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun x e => (hr x e).2.1) (convex_ball w r).isPreconnected p2 ((((hr p p2).1.continuousAt.eventually_ne p1).and
      (hr p p2).2.2).mono fun x e => (mul_eq_zero.1 e.2).resolve_left e.1) c
theorem exists_mvPoly_aeval_eq_constraint (Q : Polynomial (MvPolynomial σ ℚ)) (I : σ → κ) (j : κ) : ∃ G : MvPolynomial κ ℚ, ∀ z : κ → ℂ,
    aeval z G = polyEvalAt (Q.map (map (algebraMap ℚ ℂ))) (z ∘ I) (z j) :=
  ⟨Q.eval₂ (rename I : _ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom (X j), fun z => by
    rw [polyEvalAt, Polynomial.map_map, Polynomial.eval_map]
    refine (Polynomial.hom_eval₂ Q _ (aeval z : _ →ₐ[ℚ] ℂ).toRingHom _).trans ?_
    congr 1
    · exact RingHom.ext fun G => show aeval z (rename I G) = eval (z ∘ I) (map (algebraMap ℚ ℂ) G) by
        rw [aeval_rename, eval_map, aeval_def]
    · exact aeval_X _ _⟩
theorem exists_relation_with_nonzero_derivative2 {x : σ → ℂ} (i : AlgebraicIndependent ℚ x) {t : ℂ} (h : IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) t) :
    ∃ Q : Polynomial (MvPolynomial σ ℚ), polyEvalAt (Q.map (map (algebraMap ℚ ℂ))) x t = 0 ∧
      polyEvalAt (Q.derivative.map (map (algebraMap ℚ ℂ))) x t ≠ 0 := by
  by_contra! w
  obtain ⟨p, p0, p1⟩ := h
  obtain ⟨p, rfl⟩ := Polynomial.map_surjective i.aevalEquiv.toRingEquiv.toRingHom i.aevalEquiv.surjective p
  have e : (p.map (map (algebraMap ℚ ℂ))).map (eval x) = (p.map i.aevalEquiv.toRingEquiv.toRingHom).map (algebraMap _ ℂ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Polynomial.map · p) (RingHom.ext fun G => eval_map _ _ _)
  have k : ∀ m, polyEvalAt ((Polynomial.derivative^[m] p).map (map (algebraMap ℚ ℂ))) x t = 0 := fun m => by
    induction m with
    | zero => exact (congrArg (Polynomial.eval t) e).trans ((Polynomial.eval_map_algebraMap _ _).trans p1)
    | succ m ih => rw [Function.iterate_succ_apply']; exact w _ ih
  refine lt_irrefl _ (Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative (t := t)
    (e.trans_ne ((Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0)) fun m _ => ?_)
  rw [Polynomial.iterate_derivative_map, Polynomial.iterate_derivative_map]
  exact k m
theorem filteredWindow : AnalyticCurveStatement := fun s κ _ η I ⟨i, alg⟩ => by
  have hP := definingIdeal_isPrime η
  choose Q q0 cartanForm_map_one using fun j => exists_relation_with_nonzero_derivative2 i (alg j)
  choose G hG using fun j => exists_mvPoly_aeval_eq_constraint (Q j) I j
  choose G' hG' using fun j => exists_mvPoly_aeval_eq_constraint (Q j).derivative I j
  refine ⟨∏ j, map (algebraMap ℚ ℂ) (G' j), by
    rw [_root_.map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => ((eval_map _ _ _).trans (hG' j η)).trans_ne (cartanForm_map_one j), fun y hy h => ?_⟩
  have on : ∀ z ∈ combinedVector η, ∀ j, polyEvalAt ((Q j).map (map (algebraMap ℚ ℂ))) (z ∘ I) (z j) = 0 := fun z u j =>
    (hG j z).symm.trans ((eval_map _ _ _).symm.trans (u _ (map_rat_mem_vanishingIdeal ((hG j η).trans (q0 j)))))
  rw [_root_.map_prod] at h
  choose b b1 _ first_index_card_le_two_pow_T hOpen8 using fun j => Siegel2.AnalyticUniformization.analytic_implicit_root_proof _ _ _ _ (on y hy j) (by
    rw [Polynomial.derivative_map, ← hG']
    exact (eval_map _ _ _).symm.trans_ne (Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ j)))
  have hRestrictContinuous : Continuous fun z : κ → ℂ => z ∘ I := continuous_pi fun c => continuous_apply (I c)
  have u : ∀ᶠ x in 𝓝 y, x ∈ combinedVector η → x = fun j => b j (x ∘ I) := (eventually_all.2 fun j =>
    ((hRestrictContinuous.prodMk (continuous_apply j)).tendsto y).eventually (hOpen8 j)).mono fun z e c => funext fun j => e j (on z c j)
  have v : ∀ᶠ w in 𝓝 (y ∘ I), (fun j => b j w) ∘ I = w := (eventually_all.2 fun c =>
    ((continuous_id.prodMk (continuous_apply c)).tendsto (y ∘ I)).eventually (hOpen8 (I c))).mono fun w e =>
      funext fun c => (e c (by
        obtain ⟨H, k⟩ := exists_mvPoly_aeval_eq_constraint (Q (I c)) id c
        exact (k w).symm.trans (by rw [i.eq_zero_of_aeval_eq_zero H ((k _).trans (q0 _)), map_zero]))).symm
  have hEvalAnalytic : ∀ H : MvPolynomial κ ℂ, AnalyticAt ℂ (fun w => eval (fun j => b j w) H) (y ∘ I) := fun H =>
    AnalyticAt.aeval_mvPolynomial (f := fun w j => b j w) b1 H
  obtain ⟨𝔮, m⟩ : ∃ 𝔮 : Ideal (MvPolynomial κ ℂ), ∀ H, H ∈ 𝔮 ↔ ∀ᶠ w in 𝓝 (y ∘ I), eval (fun j => b j w) H = 0 :=
    ⟨RingHom.ker ((Germ.coeRingHom (𝓝 (y ∘ I))).comp (RingHom.pi fun w => eval fun j => b j w)), fun _ => Germ.coe_eq⟩
  have pr : 𝔮.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun e => ((m 1).1 e).exists.elim fun _ c =>
    one_ne_zero ((map_one _).symm.trans c), fun {f g} e =>
      (eventually_zero_of_mul_eventually_zero2 (hEvalAnalytic f) (hEvalAnalytic g) (by simpa only [map_mul] using (m _).1 e)).imp (m f).2 (m g).2⟩
  have z : ∀ᶠ w in 𝓝 (y ∘ I), (fun j => b j w) ∈ zeroLocus ℂ 𝔮 := by
    obtain ⟨T, rfl⟩ : ∃ T : Finset (MvPolynomial κ ℂ), Ideal.span (T : Set (MvPolynomial κ ℂ)) = 𝔮 :=
      IsNoetherian.noetherian 𝔮
    rw [zeroLocus_span]
    exact (eventually_all_finset T).2 fun H c => (m H).1 (Ideal.subset_span c)
  have z' : ∀ᶠ x in 𝓝 y, x ∈ combinedVector η → x ∈ zeroLocus ℂ 𝔮 := (u.and ((hRestrictContinuous.tendsto y).eventually z)).mono fun x e c => by
    rw [e.1 c]; exact e.2
  have le : definingIdealOver AlgNumbers η ≤ 𝔮 := fun f c => by_contra fun n => by
    obtain ⟨R, hRProperty, hR⟩ := (Siegel2.AnalyticUniformization.R.binaryField_holds κ s 𝔮 I pr (fun R e => MvPolynomial.funext (congrFun
      (AnalyticOnNhd.eq_of_eventuallyEq (.eval_mvPolynomial R) (.eval_mvPolynomial 0) ((z.and v).mono fun w c =>
        ((congrArg (eval · R) c.2).symm.trans (e _ c.1)).trans (map_zero _).symm)))) fun j =>
      ⟨_, fun e => cartanForm_map_one j (by rw [← Polynomial.derivative_map, e]; simp [polyEvalAt]), fun x c => (hG j x).symm.trans
        ((eval_map _ _ _).symm.trans (c _ ((m _).2 ((v.and (first_index_card_le_two_pow_T j)).mono fun w d =>
          (eval_map _ _ _).trans ((hG j _).trans (by rw [d.1]; exact d.2))))))⟩).1 f n
    exact hRProperty (((Siegel2.F.defining_ideal_field_descent κ AlgNumbers η).2.2 s I).2 i.algebraicClosure R
      (mem_prime_of_locally_vanishing hP hy (z'.mono fun x e d => (eval_rename _ _ _).trans (hR x (e d) (d f c)))))
  exact ⟨fun w j => b j w, ⟨analyticAt_pi_iff.2 b1, (z.and v).mono fun w e => ⟨zeroLocus_anti_mono le e.1, e.2⟩⟩, u,
    fun H c => mem_prime_of_locally_vanishing hP hy (z'.mono fun x e d => e d H ((m H).2 c))⟩

end PureShimura2.Z.A
