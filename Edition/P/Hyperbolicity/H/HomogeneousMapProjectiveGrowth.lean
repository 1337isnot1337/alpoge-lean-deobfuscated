/- Reading edition
Combines projective derivative estimates for homogeneous polynomial maps with removal of
disc zeros and rescaling to establish the amplified growth bound.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2

private lemma contDiff_polynomial_eval {M : ℕ} (p : MvPolynomial (Fin M) ℂ) :
    ContDiff ℂ 1 fun v : ComplexVec M => MvPolynomial.eval v p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff ℂ 1 fun _ : ComplexVec M => c)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private lemma eval_smul_of_homogeneous25 {M e : ℕ} {p : MvPolynomial (Fin M) ℂ} (hp : p.IsHomogeneous e)
    (c : ℂ) (v : ComplexVec M) : MvPolynomial.eval (c • v) p = c ^ e * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegSum : ∑ i ∈ d.support, d i = e := by
    have := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hDegSum]
  ring

private lemma sup_norm_sq_le_norm_sq {N : ℕ} (v : ComplexVec N) : ‖v‖ ^ 2 ≤ normSq2 v := by
  have h0 : 0 ≤ normSq2 v := Finset.sum_nonneg fun i _ => by positivity
  have hle : ‖v‖ ≤ Real.sqrt (normSq2 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.le_sqrt (norm_nonneg _) h0]
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (normSq2 v) ^ 2 := by gcongr
    _ = normSq2 v := Real.sq_sqrt h0

private lemma norm_sq_le_dim_mul_sup_norm_sq {N : ℕ} (v : ComplexVec N) : normSq2 v ≤ N * ‖v‖ ^ 2 := by
  unfold normSq2
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma star_dot_self_eq_sq_norm3 {N : ℕ} (v : ComplexVec N) : star v ⬝ᵥ v = (normSq2 v : ℂ) := by
  unfold normSq2 dotProduct
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.conj_mul']

private lemma norm_sq_pos_of_ne_zero3 {N : ℕ} {v : ComplexVec N} (hWitness : v ≠ 0) : 0 < normSq2 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hWitness
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma projective_metric_smul_right {N : ℕ} (y V : ComplexVec N) (c : ℂ) : projectiveMetricSq y (c • V) = ‖c‖ ^ 2 * projectiveMetricSq y V := by
  have h1 : normSq2 (c • V) = ‖c‖ ^ 2 * normSq2 V := by
    unfold normSq2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_pow]
  unfold projectiveMetricSq
  rw [h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma projective_form_deriv_of_local_smul (hG : GramExistenceAndDeterminantChange) {N : ℕ} {X F : ℂ → ComplexVec N} {q : ℂ → ℂ}
    (hX : X =ᶠ[𝓝 0] fun z => q z • F z) (hq : DifferentiableAt ℂ q 0) (hQZeroNe3 : q 0 ≠ 0)
    (hF : DifferentiableAt ℂ F 0) (hF0 : F 0 ≠ 0) :
    projectiveMetricSq (X 0) (deriv X 0) = projectiveMetricSq (F 0) (deriv F 0) := by
  have h0 : X 0 = q 0 • F 0 := hX.eq_of_nhds
  have hd : deriv X 0 = q 0 • deriv F 0 + deriv q 0 • F 0 := by
    rw [hX.deriv_eq]
    exact (hq.hasDerivAt.smul hF.hasDerivAt).deriv
  rw [h0, hd]
  exact (((hG N 0).2 (F 0) hF0).2 (deriv F 0)).2.2.2 (q 0) (deriv q 0) hQZeroNe3

private lemma projective_form_homogeneous_map_le (hG : GramExistenceAndDeterminantChange) {M N e : ℕ} (b : Fin N → MvPolynomial (Fin M) ℂ)
    (hb : ∀ i, (b i).IsHomogeneous e) {G : ℂ → ComplexVec M} (hGDiff5 : DifferentiableAt ℂ G 0) (hGZeroNe4 : G 0 ≠ 0)
    (hbG : (fun l => MvPolynomial.eval (G 0) (b l)) ≠ 0) :
    projectiveMetricSq (fun l => MvPolynomial.eval (G 0) (b l)) (deriv (fun z l => MvPolynomial.eval (G z) (b l)) 0) ≤
      N * ‖fderiv ℂ (fun v : ComplexVec M => fun l => MvPolynomial.eval v (b l)) (G 0)‖ ^ 2 * normSq2 (G 0) /
        normSq2 (fun l => MvPolynomial.eval (G 0) (b l)) * projectiveMetricSq (G 0) (deriv G 0) := by
  set polyMap2 : ComplexVec M → ComplexVec N := fun v l => MvPolynomial.eval v (b l) with hScaleDef3
  set v := G 0 with hWitness
  set L := fderiv ℂ polyMap2 v with hL
  have hContDiffB2 : ContDiff ℂ 1 polyMap2 := contDiff_pi.2 fun l => contDiff_polynomial_eval (b l)
  have hDiff2 : Differentiable ℂ polyMap2 := hContDiffB2.differentiable (by norm_num)
  set κ : ℂ := -(star v ⬝ᵥ deriv G 0) / (normSq2 v : ℂ) with hκ
  set c : ℂ → ℂ := fun z => 1 + κ * z with hc
  set W : ComplexVec M := deriv G 0 + κ • v with hW
  have hcd : HasDerivAt c κ 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_mul κ).const_add 1
    convert h using 1
    · rfl
    · simp
  have hDerivSmul : HasDerivAt (fun z => c z • G z) W 0 := by
    have h := hcd.smul hGDiff5.hasDerivAt
    have e : c 0 • deriv G 0 + κ • G 0 = W := by simp [hc, hW, hWitness]
    rw [e] at h
    exact h
  have hDerivComp : HasDerivAt (fun z => polyMap2 (c z • G z)) (L W) 0 := by
    have h1 := (hDiff2 v).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hDerivSmul (by simp [hc, hWitness])
    exact h1
  have hScaleHomog : (fun z => polyMap2 (c z • G z)) = fun z => c z ^ e • polyMap2 (G z) := by
    funext z l
    simp [hScaleDef3, eval_smul_of_homogeneous25 (hb l)]
  have hCompDiff : DifferentiableAt ℂ (fun z => polyMap2 (G z)) 0 := (hDiff2 _).comp (0 : ℂ) hGDiff5
  have hF0 : polyMap2 (G 0) ≠ 0 := hbG
  have hMassEq : projectiveMetricSq (polyMap2 (G 0)) (deriv (fun z => polyMap2 (G z)) 0) = projectiveMetricSq (polyMap2 (G 0)) (L W) := by
    have := projective_form_deriv_of_local_smul hG (X := fun z => polyMap2 (c z • G z)) (F := fun z => polyMap2 (G z))
      (q := fun z => c z ^ e) (Filter.EventuallyEq.of_eq hScaleHomog) (hcd.differentiableAt.pow e) (by simp [hc]) hCompDiff hF0
    rw [← this, hDerivComp.deriv]
    simp [hc]
  have hNormPos : 0 < normSq2 v := norm_sq_pos_of_ne_zero3 hGZeroNe4
  have hNormSqPos2 : 0 < normSq2 (polyMap2 (G 0)) := norm_sq_pos_of_ne_zero3 hF0
  have hOrth : star v ⬝ᵥ W = 0 := by
    rw [hW, dotProduct_add, dotProduct_smul, star_dot_self_eq_sq_norm3, hκ, smul_eq_mul]
    have : (normSq2 v : ℂ) ≠ 0 := by exact_mod_cast hNormPos.ne'
    field_simp
    ring
  have hMassDiv : projectiveMetricSq v W = normSq2 W / normSq2 v := by
    unfold projectiveMetricSq
    rw [hOrth, norm_zero]
    field_simp
    ring
  have hinv : projectiveMetricSq v W = projectiveMetricSq v (deriv G 0) := by
    have := (((hG M 0).2 v hGZeroNe4).2 (deriv G 0)).2.2.2 1 κ one_ne_zero
    simpa [hW] using this
  have hbound : projectiveMetricSq (polyMap2 (G 0)) (L W) ≤ normSq2 (L W) / normSq2 (polyMap2 (G 0)) :=
    (((hG N 0).2 (polyMap2 (G 0)) hF0).2 (L W)).2.2.1
  have hNormLe : normSq2 (L W) ≤ N * ‖L‖ ^ 2 * normSq2 W := by
    calc normSq2 (L W) ≤ N * ‖L W‖ ^ 2 := norm_sq_le_dim_mul_sup_norm_sq _
      _ ≤ N * (‖L‖ ^ 2 * ‖W‖ ^ 2) := by
          gcongr
          rw [← mul_pow]
          gcongr
          exact L.le_opNorm W
      _ ≤ N * (‖L‖ ^ 2 * normSq2 W) := by gcongr; exact sup_norm_sq_le_norm_sq W
      _ = N * ‖L‖ ^ 2 * normSq2 W := by ring
  have hNormEq : normSq2 W = normSq2 v * projectiveMetricSq v (deriv G 0) := by
    rw [← hinv, hMassDiv]; field_simp
  show projectiveMetricSq (polyMap2 (G 0)) (deriv (fun z => polyMap2 (G z)) 0) ≤ N * ‖L‖ ^ 2 * normSq2 v / normSq2 (polyMap2 (G 0)) * projectiveMetricSq v (deriv G 0)
  rw [hMassEq]
  calc projectiveMetricSq (polyMap2 (G 0)) (L W) ≤ normSq2 (L W) / normSq2 (polyMap2 (G 0)) := hbound
    _ ≤ N * ‖L‖ ^ 2 * normSq2 W / normSq2 (polyMap2 (G 0)) := by gcongr
    _ = N * ‖L‖ ^ 2 * normSq2 v / normSq2 (polyMap2 (G 0)) * projectiveMetricSq v (deriv G 0) := by rw [hNormEq]; ring

private lemma exists_nonvanishing_half_disc_lift {M : ℕ} {S : Set (ComplexVec M)} (hS : IsPuncturedClosedCone S) {Y : ℂ → ComplexVec M}
    (hY : DifferentiableOn ℂ Y (ball 0 1)) (hMemS8 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ insert 0 S) (hYZeroNe2 : Y 0 ≠ 0) :
    ∃ (G : ℂ → ComplexVec M) (p : ℂ → ℂ), DifferentiableOn ℂ G (ball 0 (1 / 2)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) ∧ G 0 = Y 0 ∧ DifferentiableAt ℂ p 0 ∧ p 0 = 1 ∧
        Y =ᶠ[𝓝 0] fun z => p z • G z := by
  set U : Set ℂ := closedBall 0 (1 / 2) with hU
  have hUSubBall : U ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hAnalytic : AnalyticOnNhd ℂ Y (ball 0 1) := hY.analyticOnNhd isOpen_ball
  have hZeroMem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hYCont : ContinuousAt Y 0 := (hAnalytic 0 hZeroMem).continuousAt
  have hMero : MeromorphicOn Y (ball 0 1) := hAnalytic.meromorphicOn
  have hOrderNe : meromorphicOrderAt Y 0 ≠ ⊤ := by
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hMero 0 hZeroMem)]
    exact nhdsWithin_le_nhds (hYCont.eventually_ne hYZeroNe2)
  have hOrderNeU : ∀ u : U, meromorphicOrderAt Y u ≠ ⊤ := fun u =>
    hMero.meromorphicOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) 1).isPreconnected hZeroMem (hUSubBall u.2) hOrderNe
  obtain ⟨g, hga, hgne, hFactor⟩ := (hMero.mono_set hUSubBall).extract_zeros_poles hOrderNeU
    ((MeromorphicOn.divisor Y U).finiteSupport (isCompact_closedBall 0 (1 / 2)))
  set P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ MeromorphicOn.divisor Y U u
  have hnz : Y ⁻¹' {0}ᶜ ∈ codiscreteWithin U :=
    codiscreteWithin_mono hUSubBall (hAnalytic.preimage_zero_mem_codiscreteWithin hYZeroNe2 hZeroMem
      ⟨⟨0, hZeroMem⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩)
  set T : Set ℂ := {z | Y z = (P • g) z} ∩ Y ⁻¹' {0}ᶜ
  have hT : T ∈ codiscreteWithin U := Filter.inter_mem hFactor hnz
  have hEventually : ∀ z ∈ ball (0 : ℂ) (1 / 2), ∀ᶠ w in 𝓝[≠] z, w ∈ T ∧ w ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have hzMem : z ∈ U := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hT) z hzMem
    have h2 : U ∈ 𝓝[≠] z := nhdsWithin_le_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    have h3 : ball (0 : ℂ) 1 ∈ 𝓝[≠] z := nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hUSubBall hzMem))
    filter_upwards [h1, h2, h3] with w hw1 hYNe4 hWMem19
    refine ⟨?_, hWMem19⟩
    rcases hw1 with hw1 | hw1
    · exact hw1
    · exact absurd hYNe4 hw1
  have hgMemS : ∀ z ∈ ball (0 : ℂ) (1 / 2), g z ∈ S := by
    intro z hz
    have hzMem : z ∈ U := ball_subset_closedBall hz
    have hEventually49 : ∀ᶠ w in 𝓝[≠] z, g w ∈ insert 0 S := by
      filter_upwards [hEventually z hz] with w ⟨⟨hw1, hYNe4⟩, hWMem19⟩
      have hYNe : Y w ≠ 0 := hYNe4
      have hYEq13 : Y w = P w • g w := hw1
      have hPNe : P w ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hYEq13
        exact hYNe hYEq13
      have hMemS8 : Y w ∈ S := ((hMemS8 w hWMem19).resolve_left hYNe)
      have : g w = (P w)⁻¹ • Y w := by rw [hYEq13, smul_smul, inv_mul_cancel₀ hPNe, one_smul]
      rw [this]
      exact Or.inr (hS.2.2 _ hMemS8 _ (inv_ne_zero hPNe))
    have hmem : g z ∈ insert 0 S :=
      hS.2.1.mem_of_tendsto ((hga z hzMem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hEventually49
    exact hmem.resolve_left (hgne ⟨z, hzMem⟩)
  have hZeroMemU : (0 : ℂ) ∈ U := mem_closedBall_self (by norm_num)
  have hZeroMemBall : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hgne ⟨0, hZeroMemU⟩)
  have hgCont : ContinuousAt g 0 := (hga 0 hZeroMemU).continuousAt
  have hGDiffAt2 : DifferentiableAt ℂ g 0 := (hga 0 hZeroMemU).differentiableAt
  have hYDiff2 : DifferentiableAt ℂ Y 0 := (hAnalytic 0 hZeroMem).differentiableAt
  set p₀ : ℂ → ℂ := fun z => Y z i / g z i
  have hgi : ∀ᶠ w in 𝓝 (0 : ℂ), g w i ≠ 0 :=
    ((continuous_apply i).continuousAt.comp hgCont).eventually_ne hi
  have hP0DiffAt : DifferentiableAt ℂ p₀ 0 :=
    (differentiableAt_pi.1 hYDiff2 i).div (differentiableAt_pi.1 hGDiffAt2 i) hi
  have hYEqSmul : Y =ᶠ[𝓝[≠] 0] fun z => p₀ z • g z := by
    filter_upwards [hEventually 0 hZeroMemBall, nhdsWithin_le_nhds hgi] with w ⟨⟨hw1, _⟩, _⟩ hwi
    have hYEq13 : Y w = P w • g w := hw1
    have hYwEq : Y w i = P w * g w i := by rw [hYEq13]; rfl
    have : p₀ w = P w := by simp only [p₀]; rw [hYwEq, mul_div_cancel_right₀ _ hwi]
    rw [this, hYEq13]
  have hN : Y =ᶠ[𝓝 0] fun z => p₀ z • g z :=
    (hYCont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (hP0DiffAt.continuousAt.smul hgCont)).1 hYEqSmul
  have hY0Eq : Y 0 = p₀ 0 • g 0 := hN.eq_of_nhds
  have hc : p₀ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hY0Eq
    exact hYZeroNe2 hY0Eq
  refine ⟨fun z => p₀ 0 • g z, fun z => p₀ z / p₀ 0, ?_, ?_, hY0Eq.symm, hP0DiffAt.div_const _, div_self hc, ?_⟩
  · show DifferentiableOn ℂ (p₀ 0 • g) _
    exact ((hga.differentiableOn).mono ball_subset_closedBall).const_smul _
  · intro z hz
    exact hS.2.2 _ (hgMemS z hz) _ hc
  · filter_upwards [hN] with w hw
    rw [hw, smul_smul, div_mul_cancel₀ _ hc]

private lemma half_disc_projective_form_le {M : ℕ} {S : Set (ComplexVec M)} {D : ℝ}
    (hD : ∀ X : ℂ → ComplexVec M, DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) →
      projectiveMetricSq (X 0) (deriv X 0) ≤ D)
    {G : ℂ → ComplexVec M} (hG : DifferentiableOn ℂ G (ball 0 (1 / 2))) (hGMem19 : ∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) :
    projectiveMetricSq (G 0) (deriv G 0) ≤ 4 * D := by
  have hmaps : ∀ w ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * w ∈ ball (0 : ℂ) (1 / 2) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul]
    norm_num
    linarith
  have hGHalfDiffOn : DifferentiableOn ℂ (fun w => G ((1 / 2 : ℂ) * w)) (ball 0 1) :=
    hG.comp (differentiableOn_id.const_mul _) hmaps
  have hGZeroNe4 : DifferentiableAt ℂ G 0 := hG.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have h := hD _ hGHalfDiffOn fun w hw => hGMem19 _ (hmaps w hw)
  have hd : deriv (fun w => G ((1 / 2 : ℂ) * w)) 0 = (1 / 2 : ℂ) • deriv G 0 := by
    rw [deriv_comp_mul_left]
    simp
  simp only [mul_zero, hd, projective_metric_smul_right] at h
  norm_num at h
  linarith

theorem amplified_growth : LocalBoundOfConstantEntireCurvesStep := by
  intro hG hB N n M e C S a b h hS hSpan11 he hb hab y hy hhy
  obtain ⟨degBound, hDLe⟩ := hB M S hS hSpan11
  set A : ComplexVec N → ComplexVec M := fun x i => MvPolynomial.eval x (a i)
  set polyMap2 : ComplexVec M → ComplexVec N := fun v l => MvPolynomial.eval v (b l)
  have hAContDiff : ContDiff ℂ 1 A := contDiff_pi.2 fun i => contDiff_polynomial_eval (a i)
  have hContDiffB : ContDiff ℂ 1 polyMap2 := contDiff_pi.2 fun l => contDiff_polynomial_eval (b l)
  have hEvalContDiff : ContDiff ℂ 1 fun x : ComplexVec N => MvPolynomial.eval x h := contDiff_polynomial_eval h
  have hBA : ∀ x ∈ C.periodPoints2, polyMap2 (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [polyMap2, A] using (hab x hx).2 l
  have hBoundZero : polyMap2 0 = 0 := funext fun l => by
    have := eval_smul_of_homogeneous25 (hb l) 0 0
    simpa [polyMap2, zero_pow he.ne'] using this
  have hNormSqCont : ∀ {k : ℕ}, Continuous fun v : ComplexVec k => normSq2 v := fun {k} => by
    unfold normSq2; fun_prop
  set K : ComplexVec M → ℝ := fun v => N * ‖fderiv ℂ polyMap2 v‖ ^ 2 * normSq2 v / normSq2 (polyMap2 v)
  have hScaleANe : polyMap2 (A y) ≠ 0 := by rw [hBA y hy]; exact smul_ne_zero hhy hy.1
  have hKc : ContinuousAt K (A y) := by
    have h1 : Continuous (fderiv ℂ polyMap2) := hContDiffB.continuous_fderiv one_ne_zero
    refine ContinuousAt.div ?_ (hNormSqCont.comp hContDiffB.continuous).continuousAt (norm_sq_pos_of_ne_zero3 hScaleANe).ne'
    exact ((continuousAt_const.mul ((continuous_norm.comp h1).pow 2).continuousAt).mul hNormSqCont.continuousAt)
  have hEventually49 : ∀ᶠ x in 𝓝 y, K (A x) ≤ K (A y) + 1 ∧ MvPolynomial.eval x h ≠ 0 := by
    have h1 : ∀ᶠ v in 𝓝 (A y), K v < K (A y) + 1 := hKc.eventually (gt_mem_nhds (lt_add_one _))
    exact (hAContDiff.continuous.continuousAt.eventually h1 |>.mono fun x hx => hx.le).and
      (hEvalContDiff.continuous.continuousAt.eventually_ne hhy)
  have hNormSqNonneg : ∀ {k : ℕ} (v : ComplexVec k), 0 ≤ normSq2 v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have hK0 : 0 ≤ K (A y) + 1 := by
    have : 0 ≤ K (A y) := div_nonneg (mul_nonneg (by positivity) (hNormSqNonneg _)) (hNormSqNonneg _)
    linarith
  refine ⟨(K (A y) + 1) * (4 * degBound), ?_⟩
  filter_upwards [hEventually49] with x ⟨hxK, hxh⟩
  intro X hX hX0Eq
  have hxPeriod : x ∈ C.periodPoints2 := hX0Eq ▸ hX.2 0 (mem_ball_self one_pos)
  have hAXDiffOn : DifferentiableOn ℂ (fun z => A (X z)) (ball 0 1) :=
    (hAContDiff.differentiable one_ne_zero).comp_differentiableOn hX.1
  have hMemS8 : ∀ z ∈ ball (0 : ℂ) 1, A (X z) ∈ insert 0 S := fun z hz => (hab (X z) (hX.2 z hz)).1
  have hYZeroNe2 : A (X 0) ≠ 0 := by
    intro h0
    have h1 : polyMap2 (A x) = 0 := by rw [← hX0Eq, h0, hBoundZero]
    rw [hBA x hxPeriod] at h1
    exact smul_ne_zero hxh hxPeriod.1 h1
  obtain ⟨G, p, hGDiff5, hGMem19, hGZeroNe4, hpd, hp0, hGSpec⟩ := exists_nonvanishing_half_disc_lift hS hAXDiffOn hMemS8 hYZeroNe2
  have hGDiffAt : DifferentiableAt ℂ G 0 := hGDiff5.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have hXDiffAt : DifferentiableAt ℂ X 0 := hX.1.differentiableAt (ball_mem_nhds 0 one_pos)
  have hG0EqA : G 0 = A x := by rw [hGZeroNe4, hX0Eq]
  have hG0Ne : G 0 ≠ 0 := hGZeroNe4 ▸ hYZeroNe2
  have hF0 : polyMap2 (G 0) = MvPolynomial.eval x h • x := by rw [hG0EqA, hBA x hxPeriod]
  have hScaleGNe : polyMap2 (G 0) ≠ 0 := hF0 ▸ smul_ne_zero hxh hxPeriod.1
  have hCompDiff : DifferentiableAt ℂ (fun z => polyMap2 (G z)) 0 := (hContDiffB.differentiable one_ne_zero (G 0)).comp 0 hGDiffAt
  have hEvalDiff : DifferentiableAt ℂ (fun z => MvPolynomial.eval (X z) h) 0 :=
    (hEvalContDiff.differentiable one_ne_zero (X 0)).comp 0 hXDiffAt
  have hEvalNe0 : MvPolynomial.eval (X 0) h ≠ 0 := hX0Eq ▸ hxh
  have hQuotDiffAt : DifferentiableAt ℂ (fun z => p z ^ e / MvPolynomial.eval (X z) h) 0 := (hpd.pow e).div hEvalDiff hEvalNe0
  have hQZeroNe3 : p 0 ^ e / MvPolynomial.eval (X 0) h ≠ 0 := by simp [hp0, hEvalNe0]
  have hXEqSmul : X =ᶠ[𝓝 0] fun z => (p z ^ e / MvPolynomial.eval (X z) h) • polyMap2 (G z) := by
    filter_upwards [hGSpec, hEvalDiff.continuousAt.eventually_ne hEvalNe0, ball_mem_nhds (0 : ℂ) one_pos] with z hz hEvalNe33 hzb
    have h1 : polyMap2 (A (X z)) = MvPolynomial.eval (X z) h • X z := hBA (X z) (hX.2 z hzb)
    have h2 : polyMap2 (A (X z)) = p z ^ e • polyMap2 (G z) := by
      rw [hz]; funext l; simp [polyMap2, eval_smul_of_homogeneous25 (hb l)]
    rw [h2] at h1
    rw [div_eq_mul_inv, mul_comm, mul_smul, h1, smul_smul, inv_mul_cancel₀ hEvalNe33, one_smul]
  have hStepOne := projective_form_deriv_of_local_smul hG hXEqSmul hQuotDiffAt hQZeroNe3 hCompDiff hScaleGNe
  have hStepTwo := projective_form_homogeneous_map_le hG b hb hGDiffAt hG0Ne hScaleGNe
  have step3 := half_disc_projective_form_le hDLe hGDiff5 hGMem19
  have hDerivNonneg : 0 ≤ projectiveMetricSq (G 0) (deriv G 0) := (((hG M 0).2 (G 0) hG0Ne).2 (deriv G 0)).2.1
  calc projectiveMetricSq x (deriv X 0) = projectiveMetricSq (polyMap2 (G 0)) (deriv (fun z => polyMap2 (G z)) 0) := hX0Eq ▸ hStepOne
    _ ≤ K (G 0) * projectiveMetricSq (G 0) (deriv G 0) := hStepTwo
    _ ≤ (K (A y) + 1) * projectiveMetricSq (G 0) (deriv G 0) := mul_le_mul_of_nonneg_right (hG0EqA ▸ hxK) hDerivNonneg
    _ ≤ (K (A y) + 1) * (4 * degBound) := mul_le_mul_of_nonneg_left step3 hK0

end ArithmeticCore.Hyperbolic2
