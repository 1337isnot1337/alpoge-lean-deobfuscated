/- Reading edition
Uses positivity bounds for a twisted Killing form and a quantitative inverse-type
construction to build a holomorphic local chart map near the identity with controlled norm
and derivative.
-/

import P.PureShimura.P.ParametrizedThetaCharts
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.EffectiveBounds3
open PureShimura2 PureShimura2.L Matrix Complex Metric
open GeometricPointStabilizers.bigN (toFun2 norm_mulVec_le_card_mul)
variable {D : Datum2} {b : ℕ}

theorem killing_positive_lattice_bound (exists_model_with_given_periods : 4 ≤ b) (l : D.n ≤ b) (h : ∀ y ∈ D.X, let T := b * (1 + ‖y‖) ^ 2
    (∀ x, ‖x‖ ^ 2 ≤ T * (x ⬝ᵥ D.twistedKillingForm y *ᵥ x)) ∧ ∀ i j, |D.twistedKillingForm y i j| ≤ T) (U y N v) (o : D.TorsionMatrixCompatibility U y) (p : D.IsCellProjection U N v) (i j) :
    |(v i j : ℝ)| ≤ N * (b * (1 + ‖y‖)) ^ b := by
  obtain ⟨h1, h2⟩ := h y o.1
  obtain ⟨m, z⟩ := p.2 (Pi.single j 1)
  have k := PrimeFiltrationFamily.map_real_span_mem (toLinearMap₂' ℝ (killingMatrix2 D.L ℝ) (countable_algebraicClosure_rat ((N : ℚ) • matrixCentralizer (Pi.single j 1) - matrixCentralizer (v *ᵥ Pi.single j 1)))) ⊥ (fun a ha => by
    rw [toLinearMap₂'_apply', PrimeFiltrationFamily.killing_pairing_rat_cast_real, z a ha]; simp) (PrimeFiltrationFamily.involution_mulVec_mem_real_span o (PrimeFiltrationFamily.mem_real_span_iff_rho_add_central m))
  have e : |(v i j : ℝ)| ≤ ‖countable_algebraicClosure_rat (matrixCentralizer (v *ᵥ Pi.single j 1))‖ := le_of_eq_of_le (by simp [countable_algebraicClosure_rat, matrixCentralizer]) (norm_le_pi_norm _ i)
  rw [toLinearMap₂'_apply', Submodule.mem_bot, ← neg_eq_zero, ← PrimeFiltrationFamily.twisted_killing_pairing_eq, show countable_algebraicClosure_rat ((N : ℚ) • matrixCentralizer (Pi.single j 1) -
    matrixCentralizer (v *ᵥ Pi.single j 1)) = Pi.single j (N : ℝ) - countable_algebraicClosure_rat (matrixCentralizer (v *ᵥ Pi.single j 1)) from funext fun a => by
      by_cases c : a = j <;> simp [countable_algebraicClosure_rat, matrixCentralizer, c], sub_dotProduct, single_dotProduct, sub_eq_zero] at k
  generalize countable_algebraicClosure_rat (matrixCentralizer (v *ᵥ Pi.single j 1)) = w at k e
  have b1 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (le_trans (by decide) exists_model_with_given_periods)
  have n : (D.n : ℝ) ≤ b ^ 2 := (Nat.cast_le.2 l).trans (le_self_pow₀ b1 two_ne_zero)
  have q : D.n * (b * (1 + ‖y‖) ^ 2) ^ 2 ≤ (b * (1 + ‖y‖)) ^ b := ((mul_le_mul_of_nonneg_right n (by positivity)).trans_eq (by ring)).trans
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le b1 (le_add_of_nonneg_right (norm_nonneg y))) exists_model_with_given_periods)
  have hScaledNormSqNonneg : 0 ≤ b * (1 + ‖y‖) ^ 2 := by positivity
  replace h1 := h1 w
  generalize b * (1 + ‖y‖) ^ 2 = T at h1 h2 q hScaledNormSqNonneg
  have s : (D.twistedKillingForm y *ᵥ w) j ≤ D.n * (T * ‖w‖) := (Finset.sum_le_card_nsmul Finset.univ (fun a => D.twistedKillingForm y j a * w a) _ fun a _ =>
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul (h2 j a) (norm_le_pi_norm w a) (abs_nonneg _) hScaledNormSqNonneg))).trans_eq (by simp)
  have t := h1.trans (mul_le_mul_of_nonneg_left (k.symm.trans_le (mul_le_mul_of_nonneg_left s N.cast_nonneg)) hScaledNormSqNonneg)
  refine e.trans (le_trans (le_of_not_gt fun c => ?_) (mul_le_mul_of_nonneg_left q N.cast_nonneg))
  linarith [mul_pos (lt_of_le_of_lt (by positivity) c) (sub_pos.2 c)]

theorem exists_fourth_roots {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (a : E →L[ℂ] V →L[ℂ] V) (F : V →L[ℂ] W) {e : E} {y : V} {x b : ℝ} (x1 : 1 ≤ x)
    (ha : ‖a‖ ≤ x) (he : ‖e‖ ≤ 1) (hF : ‖F‖ ≤ x) (hy : ‖y‖ ≤ x) (hb : 200 * x ^ 4 ≤ b) (z : a e y = 0) {q M : E → V →L[ℂ] V}
    (hq : ∀ g, q g = (2 : ℂ)⁻¹ • (I • 1 - a g)) (hM : ∀ g, M g = q g * a g * (q e * a e) + (1 - q g * a g) * (1 - q e * a e))
    (m1 : M e = 1) {Φ : E → W} (hΦ : ∀ g, Φ g = F (I • Ring.inverse (M g) (q g (a g y)))) : DifferentiableOn ℂ Φ (ball e b⁻¹) ∧
      (∀ g ∈ ball e b⁻¹, IsUnit (M g) ∧ ‖Φ g‖ ≤ b * ‖g - e‖) ∧ ∀ d, fderiv ℂ Φ e d = F (I • q e (a d y)) := by
  have hOneLeXFourth : 1 ≤ x ^ 4 := one_le_pow₀ x1
  have hOneLeXSq : 1 ≤ x ^ 2 := one_le_pow₀ x1
  have exists_injective_family_of_distinct_fibers : 0 < b := by linarith
  have n1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hADifferentiable := a.differentiable
  have dq : Differentiable ℂ q := by rw [funext hq]; fun_prop
  have hMDifferentiable : Differentiable ℂ M := by rw [funext hM]; fun_prop
  have b1 : ∀ g ∈ ball e 1, ‖q g‖ ≤ 2 * x ∧ ‖q g * a g‖ ≤ 4 * x ^ 2 ∧ ‖1 - q g * a g‖ ≤ 5 * x ^ 2 := fun g m => by
    have u : ‖a g‖ ≤ x * 2 := a.le_of_opNorm_le_of_le ha (by linarith [norm_sub_norm_le g e, mem_ball_iff_norm.1 m])
    have v : ‖q g‖ ≤ 2 * x := by
      have := norm_sub_le (I • (1 : V →L[ℂ] V)) (a g)
      rw [norm_smul, norm_I] at this
      rw [hq, norm_smul, norm_inv, Complex.norm_two]
      linarith
    have w : ‖q g * a g‖ ≤ 4 * x ^ 2 := (norm_mul_le_of_le v u).trans_eq (by ring)
    exact ⟨v, w, (norm_sub_le _ _).trans (by linarith)⟩
  have hBallAndNormBound : ∀ g ∈ ball e b⁻¹, g ∈ ball e 1 ∧ ‖1 - M g‖ ≤ 2⁻¹ := fun g m => by
    have u := ball_subset_ball (inv_le_one_of_one_le₀ (by linarith)) m
    have o := b1 e (mem_ball_self one_pos)
    have v := GeometricPointStabilizers.bigN.lipschitz_bound (B := 41 * x ^ 4) one_pos hMDifferentiable.differentiableOn (fun g m => (congrArg _ (hM g)).trans_le ((norm_add_le_of_le
      (norm_mul_le_of_le (b1 g m).2.1 o.2.1) (norm_mul_le_of_le (b1 g m).2.2 o.2.2)).trans_eq (by ring))) u
    have w := mem_ball_iff_norm.1 m
    rw [← mul_one b⁻¹, lt_inv_mul_iff₀ exists_injective_family_of_distinct_fibers] at w
    rw [m1, norm_sub_rev (M g)] at v
    exact ⟨u, by linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (g - e))]⟩
  have hMUnitOnBall : ∀ g ∈ ball e b⁻¹, IsUnit (M g) := fun g m =>
    sub_sub_cancel 1 (M g) ▸ isUnit_one_sub_of_norm_lt_one ((hBallAndNormBound g m).2.trans_lt (by norm_num))
  have hCompDifferentiableAt : ∀ g ∈ ball e b⁻¹, DifferentiableAt ℂ (fun g => F ∘L (I • (Ring.inverse (M g) * q g))) g := fun g m =>
    (differentiableAt_const F).clm_comp ((((hMDifferentiable g).inverse (hMUnitOnBall g m)).mul (dq g)).const_smul I)
  have hPhiEq : Φ = fun g => (F ∘L (I • (Ring.inverse (M g) * q g))) (a.flip y g) := funext hΦ
  refine ⟨fun g m => hPhiEq ▸ ((hCompDifferentiableAt g m).clm_apply (a.flip y).differentiableAt).differentiableWithinAt, fun g m => ⟨hMUnitOnBall g m, ?_⟩, fun d => ?_⟩
  · have u : ‖Ring.inverse (M g)‖ ≤ 2 := by
      have := norm_add_le_of_le n1 (norm_mul_le_of_le (hBallAndNormBound g m).2 (le_refl ‖Ring.inverse (M g)‖))
      rw [sub_mul, one_mul, Ring.mul_inverse_cancel _ (hMUnitOnBall g m), add_sub_cancel] at this
      linarith
    have v := (a (g - e)).le_of_opNorm_le_of_le (a.le_of_opNorm_le ha (g - e)) hy
    rw [map_sub, _root_.sub_apply, z, sub_zero] at v
    have w := ContinuousLinearMap.le_of_opNorm_le_of_le _ u ((q g).le_of_opNorm_le_of_le (b1 g (hBallAndNormBound g m).1).1 v)
    rw [hΦ]
    refine (F.le_of_opNorm_le_of_le hF (le_of_eq_of_le (by rw [norm_smul, norm_I, one_mul]) w)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (g - e)), mul_nonneg (zero_le_one.trans hOneLeXFourth) (norm_nonneg (g - e))]
  · rw [hPhiEq, ((hCompDifferentiableAt e (mem_ball_self (inv_pos.2 exists_injective_family_of_distinct_fibers))).hasFDerivAt.clm_apply (a.flip y).hasFDerivAt).fderiv]
    simp [z, m1]

theorem exists_local_chart_map (c : FunctionalTranscendence.ThetaCoordinateChange D) {G : Matrix (Fin c.N) (Fin D.n) ℂ} {R R' X b : ℝ} (hEstimate13 : 0 ≤ R) (zilber_pink_of_orthogonal_to_both : 0 ≤ R') (s : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ R)
    (hNormLe29 : ‖permutationTags D.y₀‖ ≤ R + 1) (hOneLe11 : G * c.B = 1) (G2 : ∀ i j, ‖G i j‖ ≤ R') (hX : X = D.n * (D.n * R * (D.n * (R + 1))) + D.n * R' + (R + 1))
    (hb : 200 * X ^ 4 ≤ b) : ∃ (Φ : (Fin D.n → Fin D.n → ℂ) → Fin c.N → ℂ) (T : Vec2 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ), 0 < b⁻¹ ∧ 0 < b ∧
    DifferentiableOn ℂ Φ (ball (toFun2 1) b⁻¹) ∧ (∀ h ∈ ball (toFun2 1) b⁻¹, ‖Φ h - c.cd D.y₀‖ ≤ b * ‖h - toFun2 1‖) ∧
    (∀ Z, fderiv ℂ Φ (toFun2 1) (toFun2 (ad D.L ℂ Z)) = T Z ∧ c.B *ᵥ T Z = D.pm D.y₀ *ᵥ Z) ∧
    ∀ h, EntrywiseAnalyticAt.hasFamilySizeWithAdvice D h → toFun2 (h.map ofReal) ∈ ball (toFun2 1) b⁻¹ → c.pt (Φ (toFun2 (h.map ofReal))) = h *ᵥ D.y₀ := by
  have m0 := EntrywiseAnalyticAt.P.base_point_mem_domain (D := D)
  have t1 : (0 : ℝ) ≤ D.n * (D.n * R * (D.n * (R + 1))) := by positivity
  have t2 : (0 : ℝ) ≤ D.n * R' := by positivity
  have hXPos : 0 < X := by linarith
  have exists_injective_family_of_distinct_fibers : 0 < b := lt_of_lt_of_le (by positivity) hb
  obtain ⟨f, hf⟩ : ∃ f : (Fin D.n → Fin D.n → ℂ) →ₗ[ℂ] Vec2 D.n ℂ →ₗ[ℂ] Vec2 D.n ℂ, ∀ g v, f g v = ad D.L ℂ (of g *ᵥ permutationTags D.y₀) *ᵥ v :=
    ⟨toLin'.toLinearMap ∘ₗ adLinear D.L ℂ ∘ₗ LinearMap.applyₗ (permutationTags D.y₀) ∘ₗ toLin'.toLinearMap ∘ₗ (ofLinearEquiv ℂ).toLinearMap, fun _ _ => rfl⟩
  have fb : ∀ g v, ‖f g v‖ ≤ X * ‖g‖ * ‖v‖ := fun g v => by
    have u := (norm_mulVec_le_card_mul (M := of g) (norm_nonneg g) (fun i j => (norm_le_pi_norm (g i) j).trans (norm_le_pi_norm g i)) _).trans
      (mul_le_mul_of_nonneg_left hNormLe29 (by positivity))
    rw [hf]
    generalize of g *ᵥ permutationTags D.y₀ = w at u
    have := norm_mulVec_le_card_mul (M := ad D.L ℂ w) (by positivity) (fun i j => le_of_eq_of_le (by
      simp [ad, Matrix.sum_apply, mulVec, dotProduct, mul_comm]) ((norm_le_pi_norm _ ()).trans ((norm_mulVec_le_card_mul (M := of fun _ k =>
        (D.L.c k i j : ℂ)) hEstimate13 (fun _ k => (norm_intCast _).trans_le (s k i j)) w).trans
          (mul_le_mul_of_nonneg_left u (by positivity))))) v
    rw [Fintype.card_fin] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (show
      D.n * (D.n * R * (D.n * (R + 1))) ≤ (X : ℝ) by linarith) (norm_nonneg g))) (norm_nonneg v))
  obtain ⟨a, a1, a2⟩ : ∃ a : (Fin D.n → Fin D.n → ℂ) →L[ℂ] Vec2 D.n ℂ →L[ℂ] Vec2 D.n ℂ, ‖a‖ ≤ X ∧ ∀ g v,
      a (toFun2 g) v = ad D.L ℂ (g *ᵥ permutationTags D.y₀) *ᵥ v := ⟨f.mkContinuous₂ X fb, f.mkContinuous₂_norm_le hXPos.le fb, fun g => hf _⟩
  obtain ⟨F, f1, f2⟩ : ∃ F : Vec2 D.n ℂ →L[ℂ] Fin c.N → ℂ, ‖F‖ ≤ X ∧ ∀ v, F v = G *ᵥ v := ⟨_, G.mulVecLin.mkContinuous_norm_le hXPos.le
    fun v => (norm_mulVec_le_card_mul zilber_pink_of_orthogonal_to_both G2 v).trans (mul_le_mul_of_nonneg_right (by rw [Fintype.card_fin]; linarith) (norm_nonneg v)), fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : _ → Vec2 D.n ℂ →L[ℂ] Vec2 D.n ℂ, ∀ g, q g = (2 : ℂ)⁻¹ • (I • 1 - a g) := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : _ → Vec2 D.n ℂ →L[ℂ] Vec2 D.n ℂ, ∀ g, M g = q g * a g * (q (toFun2 1) * a (toFun2 1)) +
    (1 - q g * a g) * (1 - q (toFun2 1) * a (toFun2 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → Fin c.N → ℂ, ∀ g, Φ g = F (I • Ring.inverse (M g) (q g (a g (permutationTags D.y₀)))) := ⟨_, fun _ => rfl⟩
  have hQApply : ∀ g v, q g v = (2 : ℂ)⁻¹ • (I • v - a g v) := fun g v => by rw [hq]; rfl
  have e1 : (1 : SquareMatrix D.n ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
  have p1 : ∀ (g : SquareMatrix D.n ℝ) v, q (toFun2 (g.map ofReal)) (a (toFun2 (g.map ofReal)) v) = D.pm (g *ᵥ D.y₀) *ᵥ v := fun g v => by
    rw [hQApply, a2, a2, ← complexify_mulVec2, Datum2.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
  have p0 := p1 1
  rw [e1, one_mulVec] at p0
  have p2 : ∀ (g : SquareMatrix D.n ℝ) v, M (toFun2 (g.map ofReal)) v = (D.pm (g *ᵥ D.y₀) * D.pm D.y₀ + (1 - D.pm (g *ᵥ D.y₀)) * (1 - D.pm D.y₀)) *ᵥ v :=
    fun g v => by
      simp only [hM, _root_.add_apply, ContinuousLinearMap.mul_apply, _root_.sub_apply,
        ContinuousLinearMap.one_apply, p0, p1, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨d1, d2, d3⟩ := exists_fourth_roots a F (e := toFun2 1) (show (1 : ℝ) ≤ X by linarith) a1 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by rw [toFun2, one_apply]; split_ifs <;> simp) f1 (by linarith) hb
    (by rw [a2, one_mulVec, ad_mulVec_self]) hq hM (ContinuousLinearMap.ext fun v => by
      rw [← e1, p2]
      simp only [add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, LinearGroup.Ab.projection_idempotent2 m0, ContinuousLinearMap.one_apply]
      abel) hΦ
  have hPhiEqChart : ∀ g : SquareMatrix D.n ℝ, g *ᵥ D.y₀ ∈ D.X → toFun2 (g.map ofReal) ∈ ball (toFun2 1) (b : ℝ)⁻¹ → Φ (toFun2 (g.map ofReal)) = c.cd (g *ᵥ D.y₀) :=
    fun g u m => by
      have k := fun w => (p2 g _).symm.trans (ContinuousLinearMap.ext_iff.1 (Ring.mul_inverse_cancel _ (d2 _ m).1) w)
      have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun w => ⟨_, k w⟩))
      rw [hΦ, p1, f2, ← one_mulVec (c.cd _), ← hOneLe11, ← mulVec_mulVec, (c.bij.2 _ u).2.2]
      exact congrArg (fun w => G *ᵥ I • w) ((one_mulVec _).symm.trans ((congrArg (· *ᵥ _) i.symm).trans ((mulVec_mulVec _ _ _).symm.trans
        (congrArg _ (k _)))))
  have hPhiAtOne := hPhiEqChart 1 (by rwa [one_mulVec]) (e1.symm ▸ mem_ball_self (inv_pos.2 exists_injective_family_of_distinct_fibers))
  have hBoundAtCenter := (d2 _ (mem_ball_self (inv_pos.2 exists_injective_family_of_distinct_fibers))).2
  rw [e1, one_mulVec] at hPhiAtOne
  rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, hPhiAtOne] at hBoundAtCenter
  refine ⟨Φ, G.mulVecLin ∘ₗ (D.pm D.y₀).mulVecLin, inv_pos.2 exists_injective_family_of_distinct_fibers, exists_injective_family_of_distinct_fibers, d1, fun g m => by rw [hBoundAtCenter, sub_zero]; exact (d2 g m).2,
    fun Z => ⟨?_, ?_⟩, fun g r m => (congrArg c.pt (hPhiEqChart g (r.2 _ m0) m)).trans (c.bij.2 _ (r.2 _ m0)).2.1⟩
  · have j := congrArg (· *ᵥ Z) (ad_complex_cube D.mem)
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec] at j
    rw [d3, f2, hQApply, a2, a2, one_mulVec, ad_mul_vec_antisymm _ (permutationTags D.y₀), ad_mul_vec_antisymm Z, mulVec_neg, neg_neg, j, sub_neg_eq_add, smul_comm, smul_add, smul_smul,
      I_mul_I, neg_one_smul, neg_add_eq_sub]
    refine congrArg (G *ᵥ ·) ?_
    rw [mulVecLin_apply, Datum2.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
  · obtain ⟨w, hw⟩ := FunctionalTranscendence.WronskianJacobian.span_bounded_elements_eq_top c cayley_param_bijection lie_domain_chart_structure Z
    show c.B *ᵥ G *ᵥ D.pm D.y₀ *ᵥ Z = _
    rw [← hw, mulVec_mulVec w G, hOneLe11, one_mulVec]

end PureShimuraBounds2.EffectiveBounds3
