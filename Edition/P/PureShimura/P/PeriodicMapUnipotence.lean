/- Reading edition
Uses the q-parameter to extend periodic maps on a half-plane across the punctured disc to
its centre, shows integer matrices of bounded entries are finite, and proves periodic maps
have unipotent monodromy.
-/

import P.PureShimura.P.PeriodDomainEquivalence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.encodedChartWitness
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsWellSeparated hPrimeCase valuation_condition_algebraic_iff IsMaximalFiber IsHeightBounded3 complexify2 upperRay IsShortProduct IsSpanQuotient IsAffineModFour placeDividesInt add_nat_mem_region I_mem_region)
open Siegel2.AnalyticUniformization (upperHalf)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open Function.Periodic
variable {D : Datum2}

theorem jet_block_map_eq_top {m : ℝ} (hm : 0 < m) {q : ℂ} (h : q ∈ ball (0 : ℂ) 1) (h0 : q ≠ 0) : ∃ u ∈ upperHalf, qParam m u = q :=
  ⟨_, (norm_qParam_lt_iff hm 0 _).1 (by rw [qParam_right_inv hm.ne' h0]; simpa using h), qParam_right_inv hm.ne' h0⟩

theorem cusp_of_orders_11223 {m C : ℝ} (hm : 0 < m) {f : ℂ → ℂ} (d : ∀ u ∈ upperHalf, DifferentiableAt ℂ f u) (p : ∀ u ∈ upperHalf, f (u + m) = f u)
    (b : ∀ u ∈ upperHalf, ‖f u‖ ≤ C) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ ∀ u ∈ upperHalf, F (qParam m u) = f u := by
  have hPeriodic13 : Function.Periodic (upperHalf.indicator f) m := fun u => by
    have e : u + m ∈ upperHalf ↔ u ∈ upperHalf := by simp [upperHalf]
    by_cases h : u ∈ upperHalf
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h), p u h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e.1 h)]
  have d' : ∀ u ∈ upperHalf, DifferentiableAt ℂ (upperHalf.indicator f) u := fun u h => (d u h).congr_of_eventuallyEq
    (((isOpen_lt continuous_const continuous_im).eventually_mem h).mono fun _ h => Set.indicator_of_mem h f)
  have ev : ∀ᶠ z in comap im atTop, z ∈ upperHalf := preimage_mem_comap (Ioi_mem_atTop 0)
  refine ⟨cuspFunction m (upperHalf.indicator f), fun q h => DifferentiableAt.differentiableWithinAt ?_,
    fun u h => (eq_cuspFunction hm.ne' hPeriodic13 u).trans (Set.indicator_of_mem h f)⟩
  by_cases h0 : q = 0
  · exact h0 ▸ differentiableAt_cuspFunction_zero hm hPeriodic13 (ev.mono d') (Asymptotics.IsBigO.of_bound C (ev.mono fun z h => by
      rw [Set.indicator_of_mem h, Pi.one_apply, norm_one, mul_one]; exact b z h))
  · obtain ⟨u, hu, rfl⟩ := jet_block_map_eq_top hm h h0
    exact differentiableAt_cuspFunction hm.ne' hPeriodic13 (d' u hu)

theorem mem_of_holomorphic_disc {N : ℕ} {Ω : Set (Fin N → ℂ)} (o : IsOpen Ω) (c : Convex ℝ Ω) {F : ℂ → Fin N → ℂ}
    (d : DifferentiableOn ℂ F (ball 0 1)) (m : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → F q ∈ Ω) : F 0 ∈ Ω := by
  by_contra n
  obtain ⟨l, hl⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) c o n
  have b : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
  have k : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → ‖cexp (l (F q))‖ < ‖cexp (l (F 0))‖ := fun q h h0 => by
    rw [norm_exp, norm_exp]; exact Real.exp_lt_exp.2 (hl _ (m q h h0))
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := ((((norm_eventually_eq_of_isLocalMax (f := fun q => cexp (l (F q))) (b.mono fun q h =>
    (l.differentiableAt.comp q (d.differentiableAt (isOpen_ball.mem_nhds h))).cexp) (b.mono fun q h => by
      by_cases h0 : q = 0
      exacts [h0 ▸ le_rfl, (k q h h0).le])).and b).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  exact (k q h2 h3).ne h1

theorem remaining_condition {m : ℝ} (hm : 0 < m) {β : ℂ → Vec2 D.n ℝ} (mp : Set.MapsTo β upperHalf D.X)
    (hAnalytic2 : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) upperHalf) (p : ∀ u ∈ upperHalf, β (u + m) = β u) :
    ∃ β' : ℂ → Vec2 D.n ℝ, Set.MapsTo β' (ball 0 1) D.X ∧ AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β' u)) (ball 0 1) ∧
      ContinuousAt β' 0 ∧ ∀ u ∈ upperHalf, β' (qParam m u) = β u := by
  obtain ⟨c⟩ := chartBound_scale D
  obtain ⟨G, -, hG⟩ := FunctionalTranscendence.BoundedDomainChart.left c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  choose F d hF using fun i => cusp_of_orders_11223 (f := fun u => G (D.co D.y₀ (β u)) i) (C := C) hm (fun u h =>
    differentiableAt_pi.1 ((FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends G _).comp (hAnalytic2 u h)).differentiableAt i) (fun u h => by rw [p u h]) fun u h => by
      rw [hG _ (mp h)]; exact (norm_le_pi_norm _ i).trans (hC _ (c.bij.2 _ (mp h)).1)
  have e : ∀ u ∈ upperHalf, (fun i => F i (qParam m u)) = c.cd (β u) := fun u h => (funext fun i => hF i u h).trans (hG _ (mp h))
  have d' : DifferentiableOn ℂ (fun q i => F i q) (ball 0 1) := differentiableOn_pi.2 d
  have m1 : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → (fun i => F i q) ∈ c.Ω := fun q h h0 => by
    obtain ⟨u, hu, rfl⟩ := jet_block_map_eq_top hm h h0
    exact e u hu ▸ (c.bij.2 _ (mp hu)).1
  have hMemOmega : ∀ q ∈ ball (0 : ℂ) 1, (fun i => F i q) ∈ c.Ω := fun q h => by
    by_cases h0 : q = 0
    exacts [h0 ▸ mem_of_holomorphic_disc c.op.1 c.op.2.1 d' m1, m1 q h h0]
  have a := d'.analyticOnNhd isOpen_ball
  exact ⟨fun q => c.pt fun i => F i q, fun q h => (c.bij.1 _ (hMemOmega q h)).1, AnalyticOnNhd.congr isOpen_ball
    (fun q h => (FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends c.B.mulVecLin _).comp (a q h)) fun q h => (FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec c (hMemOmega q h)).symm,
    ContinuousAt.comp (f := fun q i => F i q) (c.hAnalytic2.1 _ (hMemOmega 0 (mem_ball_self one_pos))).continuousAt
      (a 0 (mem_ball_self one_pos)).continuousAt, fun u h => by beta_reduce; rw [e u h, (c.bij.2 _ (mp h)).2.1]⟩

theorem bounded_int_matrices_finite (n : ℕ) (B : ℝ) : {A : SquareMatrix n ℤ | Control B A}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (isCompact_closedBall (0 : ℤ) B).finite_of_discrete).subset
    fun _ h i j => mem_closedBall_zero_iff.2 (h i j)

theorem periodStatement : periodicCurveChain := fun _ _ us eq un D => by
  obtain ⟨c, hc⟩ := us D
  obtain ⟨c', he⟩ := eq D
  refine ⟨6 * c, fun m β T mp hAnalytic2 m0 hM p => ?_⟩
  have ha : ∀ (Y δ κ : ℝ) t, 0 < δ → ‖t - Y * I‖ ≤ Y - δ → Y ≤ κ * δ → Eqv D (κ ^ c) (β (Y * I)) (β t) := fun Y δ κ t h1 h2 h3 => by
    have s : ball (Y * I) Y ⊆ upperHalf := fun u h => by
      have := (abs_lt.1 ((abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 h))).1
      simpa [upperHalf] using this
    have b : t ∈ ball (Y * I) Y := mem_ball_iff_norm.2 (by linarith)
    have hRadiusPos := pos_of_mem_ball b
    exact eqv_of_le (mp (s (mem_ball_self hRadiusPos))) (mp (s b)) (pow_le_pow_left₀ (div_nonneg hRadiusPos.le (by linarith))
      ((div_le_div_of_nonneg_left hRadiusPos.le h1 (by linarith)).trans ((div_le_iff₀ h1).2 h3)) c) (hc β _ Y (mp.mono_left s) (hAnalytic2.mono s) t b)
  have E : ∀ x : ℕ, Eqv D ((x + 2) ^ (6 * c)) (β I) (β (I + x)) := fun x => by
    have x0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have k : ∀ z : ℝ, z ^ 2 ≤ x ^ 2 → Eqv D (((x + 2) ^ 3) ^ c) (β ((x ^ 2 + 1 : ℝ) * I)) (β (I + z)) := fun z h =>
      ha _ (1 / 2) _ _ one_half_pos ((abs_le_of_sq_le_sq' (by
        rw [Complex.sq_norm, normSq_apply]
        simp only [sub_re, add_re, I_re, ofReal_re, mul_re, ofReal_im, I_im, sub_im, add_im, mul_im]
        nlinarith) (by nlinarith)).2) (by nlinarith [pow_nonneg x0 3])
    have := eqv_trans2 (by positivity) (by positivity) (eqv_symm2 (k 0 (by simp))) (k x le_rfl)
    rwa [ofReal_zero, add_zero, ofReal_natCast, ← mul_pow, ← pow_add, ← pow_mul] at this
  have hPeriodic : ∀ n : ℕ, ∀ u ∈ upperHalf, β (u + (n * m : ℕ)) = act2 (T ^ n).1 (β u) := fun n u h => by
    induction n with
    | zero => rw [zero_mul, Nat.cast_zero, add_zero]; exact (arithmeticAction_one_apply _).symm
    | succ n ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, p _ (add_nat_mem_region u h _), ih, pow_succ']; exact (arithmeticAction_mul_apply _ _ _).symm
  have i0 := mp I_mem_region
  have rc : SourceCodeIndex D β → T = 1 := fun ⟨B, h⟩ => by
    obtain ⟨B', hTwoLe, hPowLe, hBLe⟩ : ∃ B' : ℝ, 2 ≤ B' ∧ 2 ^ c ≤ B' ∧ B ≤ B' :=
      ⟨max 2 (max (2 ^ c) B), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    obtain ⟨y, ⟨γ, g1, g2⟩, hyLarge⟩ := (h.and_eventually (eventually_gt_atTop
      (2 * ((bounded_int_matrices_finite D.n (B' ^ c')).toFinset.card * m : ℕ) : ℝ))).exists
    have hyPos : 0 < y := lt_of_le_of_lt (by positivity) hyLarge
    have hyIMem : (y : ℂ) * I ∈ upperHalf := by simpa [upperHalf] using hyPos
    lift γ to D.level2 3 using g1
    obtain ⟨j, -, k, -, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (_ + 1))
      (t := (bounded_int_matrices_finite D.n (B' ^ c')).toFinset) (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
      (f := fun j => (γ * T ^ j * γ⁻¹).1.1) fun j hj => by
        have l : ((j * m : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (Nat.mul_le_mul_right m (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
        have := eqv_arithmeticAction γ (ha y (y / 2) 2 (y * I + (j * m : ℕ)) (by positivity) (by
          rw [add_sub_cancel_left, norm_natCast]; linarith) (by linarith))
        exact (bounded_int_matrices_finite _ _).mem_toFinset.2 ((((((he _ (arithmeticAction_mem_of_terms γ (mp hyIMem))).2 _ (arithmeticAction_mem_of_terms γ (mp (add_nat_mem_region _ hyIMem _)))).2 _ this).2 B' hTwoLe hPowLe
          (g2.trans hBLe)).2 _ (γ * T ^ j * γ⁻¹).2 (by
            rw [hPeriodic j _ hyIMem, Subgroup.coe_mul, Subgroup.coe_mul, arithmeticAction_mul_apply, arithmeticAction_mul_apply, Subgroup.coe_inv, arithmetic_action_inv_apply2])).1)
    obtain ⟨C, hC⟩ := ((not_not.1 (mt injective_pow_iff_not_isOfFinOrder.2 fun i => ne (i (mul_left_cancel (mul_right_cancel
      (Subtype.ext (Units.ext e) : γ * T ^ j * γ⁻¹ = γ * T ^ k * γ⁻¹)))))).finite_powers.image
        fun A : D.level2 3 => ‖fun i j => A.1.1 i j‖).bddAbove
    exact Subtype.ext (Units.ext ((un _ T.1.1 C 0 hM fun n i j => by
      rw [pow_zero, mul_one]
      exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (T ^ n).1.1 i j) i)).trans (hC ⟨_, ⟨n, rfl⟩, rfl⟩)).2 rfl))
  have hPeriodic13 : T = 1 → ∃ b, HasTaggedMatrixLimit D β b ∧ Eqv D ((m + 2) ^ (6 * c)) (β I) b := fun h => by
    have m1 : (0 : ℝ) < m := Nat.cast_pos.2 m0
    obtain ⟨β', a1, a2, a3, hBeta⟩ := remaining_condition m1 mp hAnalytic2 fun u hu => (p u hu).trans (h ▸ arithmeticAction_one_apply _)
    have z := a1 (mem_ball_self one_pos)
    refine ⟨β' 0, ⟨z, (a3.tendsto.comp (((qParam_tendsto m1).mono_right nhdsWithin_le_nhds).comp (tendsto_comap_iff.2
      (tendsto_id.congr fun y => by simp)))).congr' ((eventually_gt_atTop 0).mono fun y h => hBeta _ (by simpa [upperHalf] using h))⟩, ?_⟩
    have hNormLtOne := norm_qParam_lt_one m1 I_mem_region
    have := hc β' 0 1 a1 a2 _ (mem_ball_zero_iff.2 hNormLtOne)
    rw [hBeta _ I_mem_region, sub_zero] at this
    refine eqv_of_le i0 z ((pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) ?_ c).trans (pow_le_pow_right₀ (by linarith)
      (by omega))) (eqv_symm2 this)
    have k : ‖qParam m I‖ * (1 / m + 1) ≤ 1 := by
      rw [norm_qParam, I_im, mul_one]
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← add_div]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_gt_three]) m1.le)
    rw [div_add_one m1.ne', ← mul_div_assoc, div_le_one m1] at k
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨(un _ T.1.1 ((‖β I‖ + (m + 2) ^ (6 * c) + 2) ^ c') (6 * c * c') hM fun n => ?_).1, fun h => (hPeriodic13 h).imp fun _ h => h.1,
    rc, p I I_mem_region ▸ E m, fun b hb => ?_⟩
  · have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m1 : (0 : ℝ) ≤ m := m.cast_nonneg
    have n1 : (1 : ℝ) ≤ (n + 1) ^ (6 * c) := one_le_pow₀ (by linarith)
    have hPowNonneg : (0 : ℝ) ≤ (m + 2) ^ (6 * c) := by positivity
    have hNormNonneg := norm_nonneg (β I)
    have hLeMul := le_mul_of_one_le_right (show 0 ≤ ‖β I‖ + (m + 2) ^ (6 * c) + 2 by positivity) n1
    rw [pow_mul _ (6 * c), ← mul_pow]
    refine ((((((he _ i0).2 _ (mp (add_nat_mem_region _ I_mem_region _))).2 _ (E (n * m))).2 _ (le_trans (by linarith) hLeMul) ?_
      (le_trans (by linarith) hLeMul)).2 _ (T ^ n).2 (hPeriodic n I I_mem_region)).1 :)
    calc _ ≤ (((m : ℝ) + 2) * (n + 1)) ^ (6 * c) := pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨b', h1, h2⟩ := hPeriodic13 (rc ⟨‖b‖ + 1, ((hb.2.norm.eventually_lt_const (lt_add_one _)).mono fun y h =>
      ⟨1, one_mem _, by rw [arithmeticAction_one_apply]; exact h.le⟩).frequently⟩)
    exact tendsto_nhds_unique h1.2 hb.2 ▸ h2

end PureShimura2.FinitenessEstimates.encodedChartWitness
