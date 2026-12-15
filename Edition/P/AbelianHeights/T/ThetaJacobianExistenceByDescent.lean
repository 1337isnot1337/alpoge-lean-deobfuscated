/- Reading edition
Combines finite fiber and descent hypotheses with bihomogeneous coefficient extraction and
polynomial relations for normalized Wronskians to establish theta Jacobian existence.
-/

module
public import P.AbelianHeights.T.ThetaJacobianDescentCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private def thetaBlockIndex : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → Fin 2 :=
  Sum.elim (fun _ => 0) fun _ => 1

private def bihomogeneousComponent (a c : ℕ)
    (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ :=
  weightedHomogeneousComponent (thetaConstantWeight g M) a
    (weightedHomogeneousComponent (thetaValueWeight g M) c P)

private def thetaScalingPolynomial (y : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ) :
    MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval fun i => C (y i) * X (thetaBlockIndex i)

private lemma eval_theta_scaling_polynomial (y : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ)
    (v : Fin 2 → ℂ) (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    eval v (thetaScalingPolynomial y P) = eval (fun i => y i * v (thetaBlockIndex i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [thetaScalingPolynomial]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [thetaScalingPolynomial] at hp ⊢; exact Or.inl hp

private lemma scaled_theta_eq_block_scaling (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (v : Fin 2 → ℂ) :
    scaledThetaConstantsAndValues M τ z (v 0) (v 1) = fun i => thetaConstantsAndValues M τ z i * v (thetaBlockIndex i) := by
  funext i
  cases i <;> simp [scaledThetaConstantsAndValues, thetaConstantsAndValues, thetaBlockIndex, thetaConstantVector, mul_comm]

private lemma theta_scaling_monomial (y : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ)
    (n : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M →₀ ℕ) :
    thetaScalingPolynomial y (monomial n 1) =
      monomial (n.mapDomain thetaBlockIndex) (eval y (monomial n 1)) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [thetaScalingPolynomial]
  | add n₁ n₂ h₁ h₂ =>
    have e : (monomial (n₁ + n₂) (1 : ℂ) : MvPolynomial _ ℂ) = monomial n₁ 1 * monomial n₂ 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [e, map_mul, h₁, h₂, monomial_mul_monomial, Finsupp.mapDomain_add, map_mul (eval y)]
  | single i k =>
    rw [← X_pow_eq_monomial, map_pow, map_pow, eval_X]
    simp only [thetaScalingPolynomial, aeval_X]
    rw [mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial, mul_one, Finsupp.mapDomain_single]

private lemma block_exponents_eq_theta_weights (n : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M →₀ ℕ) :
    n.mapDomain thetaBlockIndex 0 = Finsupp.weight (thetaConstantWeight g M) n ∧
      n.mapDomain thetaBlockIndex 1 = Finsupp.weight (thetaValueWeight g M) n := by
  simp only [Finsupp.mapDomain, Finsupp.weight_apply, Finsupp.sum_apply]
  constructor <;> refine Finsupp.sum_congr fun i _ => ?_ <;>
    cases i <;> simp [thetaBlockIndex, thetaConstantWeight, thetaValueWeight]

private lemma weighted_component_monomial
    (w : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℕ) (k : ℕ) (n : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M →₀ ℕ) (r : ℂ) :
    weightedHomogeneousComponent w k (monomial n r) =
      if Finsupp.weight w n = k then monomial n r else 0 := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent]
  by_cases hn : n = d
  · subst hn; split_ifs <;> simp
  · split_ifs <;> simp [coeff_monomial, hn]

private lemma coeff_scaling_eq_eval_bicomponent (y : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) (m : Fin 2 →₀ ℕ) :
    (thetaScalingPolynomial y P).coeff m = eval y (bihomogeneousComponent (m 0) (m 1) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n r =>
    have e : (monomial n r : MvPolynomial _ ℂ) = C r * monomial n 1 := by
      rw [C_mul_monomial, mul_one]
    have hm : n.mapDomain thetaBlockIndex = m ↔
        Finsupp.weight (thetaConstantWeight g M) n = m 0 ∧
          Finsupp.weight (thetaValueWeight g M) n = m 1 := by
      obtain ⟨h0, h1⟩ := block_exponents_eq_theta_weights (g := g) (M := M) n
      rw [← h0, ← h1]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨a, b⟩
        ext j
        fin_cases j
        · exact a
        · exact b
    rw [bihomogeneousComponent, weighted_component_monomial]
    conv_lhs => rw [e, map_mul, theta_scaling_monomial, algHom_C, algebraMap_eq,
      coeff_C_mul, coeff_monomial]
    by_cases h2 : Finsupp.weight (thetaValueWeight g M) n = m 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), weighted_component_monomial]
      by_cases h1 : Finsupp.weight (thetaConstantWeight g M) n = m 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true (hm.2 ⟨h1, h2⟩)), e, map_mul, eval_C]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 (hm.1 h).1)]
        simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 (hm.1 h).2)]
      simp
  | add p q hp hq => simp [hp, hq, bihomogeneousComponent]

private lemma bicomponent_is_bihomogeneous (a c : ℕ)
    (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    IsBihomogeneous (bihomogeneousComponent a c P) a c := by
  classical
  refine ⟨weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  intro n hn
  rw [bihomogeneousComponent, coeff_weightedHomogeneousComponent] at hn
  split_ifs at hn with h
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ hn
  · exact absurd rfl hn

private lemma eval_bicomponent_shift_of_scaling (y : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ)
    (Q A : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) (W κ : ℂ)
    (h : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => y i * v (thetaBlockIndex i)) Q * (v 0 ^ 2 * v 1 ^ (g + 1) * W) =
        κ * eval (fun i => y i * v (thetaBlockIndex i)) A) (a c : ℕ) :
    eval y (bihomogeneousComponent a c Q) * W =
      κ * eval y (bihomogeneousComponent (a + 2) (c + (g + 1)) A) := by
  classical
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 (g + 1) with he
  set m : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 c with hm
  have hmono : (monomial e W : MvPolynomial (Fin 2) ℂ) = C W * X 0 ^ 2 * X 1 ^ (g + 1) := by
    simp [he, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
  have hMonomialMul : monomial e W * thetaScalingPolynomial y Q = C κ * thetaScalingPolynomial y A := by
    refine funext_set (fun _ => ({0}ᶜ : Set ℂ)) (fun _ => (Set.finite_singleton 0).infinite_compl)
      fun v hvNe => ?_
    have h0 : v 0 ≠ 0 := hvNe 0 (Set.mem_univ _)
    have h1 : v 1 ≠ 0 := hvNe 1 (Set.mem_univ _)
    rw [hmono]
    simp only [map_mul, eval_theta_scaling_polynomial, map_pow, eval_C, eval_X]
    rw [← h v h0 h1]
    ring
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff (e + m)) hMonomialMul
  simp only [coeff_monomial_mul, coeff_C_mul, coeff_scaling_eq_eval_bicomponent] at hc
  have e0 : (e + m) 0 = a + 2 := by simp [he, hm]; omega
  have e1 : (e + m) 1 = c + (g + 1) := by simp [he, hm]; omega
  have m0 : m 0 = a := by simp [hm]
  have m1 : m 1 = c := by simp [hm]
  rw [e0, e1, m0, m1] at hc
  rw [mul_comm]
  exact hc

private lemma scaled_theta_mem_zero_locus {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (z : Fin g → ℂ) (s t : ℂ) :
    scaledThetaConstantsAndValues M τ z s t ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M) := by
  intro p hp
  exact (mem_vanishingIdeal_iff.mp hp) _ ⟨τ, hτ, z, s, t, rfl⟩

private lemma eval_aeval_coord4 {d : ℕ} (𝒢 : PrimitiveElementPresentation (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) d)
    (R : MvPolynomial (Fin d) ℂ) (x : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.coordProjection2 x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, PrimitiveElementPresentation.coordProjection2]

private lemma exists_wronskian_and_theta_ne_zero (hAn : ThetaSeriesAnalyticity) (hCover45 : positiveLevelThetaNonvanishing)
    (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (I : Option (Fin g) → ThetaCharacteristic g M) {z : Fin g → ℂ} (hz : thetaWronskianDet M τ z I ≠ 0) :
    ∃ z₀, thetaWronskianDet M τ z₀ I ≠ 0 ∧ thetaSeries M τ z₀ (I none) ≠ 0 := by
  have hcont : Continuous fun w => thetaWronskianDet M τ w I := by
    unfold thetaWronskianDet
    refine Continuous.matrix_det (continuous_matrix fun s t => ?_)
    cases t with
    | none =>
      exact continuousOn_univ.mp (hAn g M τ hτ (I s)).continuousOn
    | some j =>
      exact (continuousOn_univ.mp (hAn g M τ hτ (I s)).fderiv.continuousOn).clm_apply
        continuous_const
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  have hEventuallyZero : (fun w => thetaSeries M τ w (I none)) =ᶠ[nhds z] 0 := by
    filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hz] with w hw
    exact hcon w hw
  have hEqOnZero := (hAn g M τ hτ (I none)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z) hEventuallyZero
  obtain ⟨w, hw⟩ := hCover45 g M τ hM hτ (I none)
  exact hw (hEqOnZero (Set.mem_univ w))

private lemma eval_scaled_theta_map_rat (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    (eval (scaledThetaConstantsAndValues M τ z s t)).comp
        (MvPolynomial.map (algebraMap ℚ ℂ) :
          MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℚ →+* _) =
      (aeval (Sum.elim (fun c => s * thetaConstant M τ c)
        (fun c => t * thetaSeries M τ z c))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; cases i <;> simp [scaledThetaConstantsAndValues, thetaConstantVector]

private lemma descended_jacobian_is_root_of_X_mul (I : Option (Fin g) → ThetaCharacteristic g M)
    (q : Polynomial (MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℚ))
    (hq : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), sourceSiegel τ →
      q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * thetaConstant M τ c)
          (fun c => (t : ℂ) * thetaSeries M τ z c))).toRingHom
        ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (thetaWronskianDet M τ z I / (2 * Real.pi * Complex.I) ^ g)) =
          0)
    (x : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ) :
    ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
      (descendedNormalizedThetaJacobian M I x) = 0 := by
  rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.map_map, Polynomial.eval_map]
  unfold descendedNormalizedThetaJacobian
  split_ifs with h
  · obtain ⟨hτ, hx⟩ := h.choose_spec
    by_cases hs : h.choose.2.2.1 = 0
    · simp [hs]
    by_cases ht : h.choose.2.2.2 = 0
    · simp [ht]
    refine mul_eq_zero_of_right _ ?_
    have key := hq h.choose.1 h.choose.2.1 (Units.mk0 _ hs) (Units.mk0 _ ht) hτ
    have hSpec := eval_scaled_theta_map_rat (M := M) h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
    rw [← hx] at hSpec
    rw [hSpec]
    simpa using key
  · simp

private lemma descended_jacobian_eval_scaled_theta (I : Option (Fin g) → ThetaCharacteristic g M)
    (hS : ∀ (I : Option (Fin g) → ThetaCharacteristic g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), sourceSiegel τ₁ → sourceSiegel τ₂ →
      scaledThetaConstantsAndValues M τ₁ z₁ s₁ t₁ = scaledThetaConstantsAndValues M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * thetaWronskianDet M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * thetaWronskianDet M τ₂ z₂ I)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (z : Fin g → ℂ) (s t : ℂ) :
    descendedNormalizedThetaJacobian M I (scaledThetaConstantsAndValues M τ z s t) =
      s ^ 2 * t ^ (g + 1) * (thetaWronskianDet M τ z I / (2 * Real.pi * Complex.I) ^ g) := by
  have hex : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      sourceSiegel p.1 ∧ scaledThetaConstantsAndValues M τ z s t = scaledThetaConstantsAndValues M p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ⟨(τ, z, s, t), hτ, rfl⟩
  unfold descendedNormalizedThetaJacobian
  rw [dite_eq_left hex]
  have h := hS I _ _ _ _ _ _ _ _ hex.choose_spec.1 hτ hex.choose_spec.2.symm
  rw [← mul_div_assoc, ← mul_div_assoc, h]

theorem theta_jacobian_exists_of_descent : thetaJacobianExistenceFromDescent := by
  intro hFiniteFibre hSAux hFoundation hG2 hDegreeInput hDLe hPrime hCover45 hAn hMain hExistsT g
  obtain ⟨M₁, hM₁, hF⟩ := hFiniteFibre g
  obtain ⟨M₂, hM₂, hS⟩ := hSAux g
  obtain ⟨M₃, hM3Pos, hC⟩ := hFoundation g
  obtain ⟨M₄, hM4Pos, hG⟩ := hG2 g
  refine ⟨Nat.lcm (Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄)) 4,
    Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos hM₁ hM₂) (Nat.lcm_pos hM3Pos hM4Pos)) (by norm_num), ?_⟩
  intro M hM hdvd τ hτ I b hb ⟨z, hz⟩
  have hL : Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄) ∣ M := (Nat.dvd_lcm_left _ _).trans hdvd
  have d1 : M₁ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d2 : M₂ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d3 : M₃ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have hM4Dvd : M₄ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have hFourDvd : 4 ∣ M := (Nat.dvd_lcm_right _ _).trans hdvd
  obtain ⟨z₀, hZ0Spec, hZSpec⟩ := exists_wronskian_and_theta_ne_zero hAn hCover45 hM hτ I hz
  obtain ⟨hDerivAlongLine, 𝒢, h, hpres, hNondeg, hdisc⟩ := hG M hM hM4Dvd τ z₀ hτ ⟨I none, hZSpec⟩
  obtain ⟨q, hqm, hq⟩ := hF M hM d1 I
  have hP := hPrime g M hM
  have hXMulMonic : (Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).Monic :=
    Polynomial.monic_X.mul (hqm.map _)
  have hLocusImp : ∀ x ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M), eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 →
      ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
        (descendedNormalizedThetaJacobian M I x) = 0 :=
    fun x _ _ => descended_jacobian_is_root_of_X_mul I q hq x
  have hLocusSubset : {x | x ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M) ∧ eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0} ⊆
      thetaJacobianLocus g M := fun x hx => hNondeg x hx.1 (hpres.2.2.2.2.2.2.1 x hx.1 hx.2).1
  have hwc : ContinuousOn (descendedNormalizedThetaJacobian M I) (thetaJacobianLocus g M) := hC M hM d3 I
  obtain ⟨A, B, hABound, hAB⟩ :=
    hDegreeInput _ _ h hDerivAlongLine 𝒢 hP hpres _ (descendedNormalizedThetaJacobian M I) hXMulMonic hLocusImp (hwc.mono hLocusSubset)
  obtain ⟨A', k, hA'⟩ :=
    hDLe _ _ h hDerivAlongLine 𝒢 hP hpres _ (descendedNormalizedThetaJacobian M I) A B hXMulMonic hLocusImp hABound hAB
  have hEvalPowMul : ∀ x ∈ thetaJacobianLocus g M,
      eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ^ k * descendedNormalizedThetaJacobian M I x = eval x A' := by
    intro x hx
    have hContinuous : Continuous fun y : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ =>
        eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof :=
      (continuous_eval 𝒢.additional_joint_input_proof).comp (continuous_pi fun j => continuous_eval (𝒢.coord j))
    have hFc : ContinuousOn (fun y => eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof ^ k * descendedNormalizedThetaJacobian M I y -
        eval y A') (thetaJacobianLocus g M) :=
      ((hContinuous.pow k).continuousOn.mul hwc).sub (continuous_eval A').continuousOn
    have hLocusSet : {y | y ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M) ∧ eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof ≠ 0 ∧
        eval y B ≠ 0} ⊆ thetaJacobianLocus g M := fun y hy => hLocusSubset ⟨hy.1, hy.2.1⟩
    have hMainApp := hMain _ _ h hDerivAlongLine 𝒢 B hP hpres hABound hx.1
    have hmem := ((hFc x hx).mono hLocusSet).mem_closure_image hMainApp
    have hsub : (fun y => eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof ^ k * descendedNormalizedThetaJacobian M I y - eval y A') ''
        {y | y ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M) ∧ eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof ≠ 0 ∧
          eval y B ≠ 0} ⊆ {0} := by
      rintro _ ⟨y, hy, rfl⟩
      exact sub_eq_zero.mpr (hA' y hy.1 hy.2.1 hy.2.2)
    have h0 := closure_mono hsub hmem
    rw [closure_singleton, Set.mem_singleton_iff, sub_eq_zero] at h0
    exact h0
  set Q : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ := aeval 𝒢.coord 𝒢.additional_joint_input_proof ^ k
    with hQ
  have hEvalQ : ∀ x, eval x Q = eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ^ k := fun x => by
    rw [hQ, map_pow, eval_aeval_coord4]
  have hPerturb : ∀ τ' : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ' → ∀ z' : Fin g → ℂ,
      thetaSeries M τ' z' (I none) ≠ 0 → ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => thetaConstantsAndValues M τ' z' i * v (thetaBlockIndex i)) Q *
          (v 0 ^ 2 * v 1 ^ (g + 1) * thetaWronskianDet M τ' z' I) =
        (2 * Real.pi * Complex.I) ^ g *
          eval (fun i => thetaConstantsAndValues M τ' z' i * v (thetaBlockIndex i)) A' := by
    intro τ' hτ' z' hθ v h0 h1
    rw [← scaled_theta_eq_block_scaling]
    obtain ⟨T, hT, hχ⟩ := hExistsT g M hM hFourDvd τ' hτ'
    have hxg : scaledThetaConstantsAndValues M τ' z' (v 0) (v 1) ∈ thetaJacobianLocus g M := by
      refine ⟨scaled_theta_mem_zero_locus hτ' z' _ _, ⟨T, hT, ?_⟩, ⟨I none, ?_⟩⟩
      · simp only [characteristicMonomial, map_prod, eval_X] at hχ ⊢
        rw [Finset.prod_ne_zero_iff] at hχ ⊢
        intro c hc
        simpa [scaledThetaConstantsAndValues, thetaConstantVector, h0] using hχ c hc
      · simp [scaledThetaConstantsAndValues, h1, hθ]
    have he := hEvalPowMul _ hxg
    rw [descended_jacobian_eval_scaled_theta I (hS M hM d2) hτ'] at he
    rw [hEvalQ, ← he]
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ^ g ≠ 0 := by
      apply pow_ne_zero
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp
  have hEvalNeZero : thetaScalingPolynomial (thetaConstantsAndValues M τ z₀) Q ≠ 0 := by
    intro h0
    have := congrArg (eval (fun _ => (1 : ℂ))) h0
    rw [eval_theta_scaling_polynomial, map_zero] at this
    simp only [mul_one] at this
    rw [hEvalQ] at this
    exact pow_ne_zero k hdisc this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hEvalNeZero
  rw [coeff_scaling_eq_eval_bicomponent] at hm
  set a := m 0
  set c := m 1
  have hAux := bicomponent_is_bihomogeneous (g := g) (M := M) a c Q
  refine ⟨bihomogeneousComponent (a + 2) (c + (g + 1)) A',
    bihomogeneousComponent a c Q * X (Sum.inl b) ^ 2 * X (Sum.inr (I none)) ^ (g + 1), a + 2,
    c + (g + 1), bicomponent_is_bihomogeneous _ _ _, ⟨?_, ?_⟩, ?_, z₀, ?_, hZ0Spec⟩
  · convert (hAux.1.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [thetaConstantWeight]
  · convert (hAux.2.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [thetaValueWeight]
  · intro τ' hτ' z'
    by_cases hθ : thetaSeries M τ' z' (I none) = 0
    · simp [thetaConstantsAndValues, hθ]
    · have key := eval_bicomponent_shift_of_scaling (thetaConstantsAndValues M τ' z') Q A' (thetaWronskianDet M τ' z' I)
        ((2 * Real.pi * Complex.I) ^ g) (hPerturb τ' hτ' z' hθ) a c
      simp only [map_mul, map_pow, eval_X, thetaConstantsAndValues, Sum.elim_inl, Sum.elim_inr]
      simp only [thetaConstantsAndValues] at key
      linear_combination (thetaConstant M τ' b ^ 2 * thetaSeries M τ' z' (I none) ^ (g + 1)) * key
  · simp only [map_mul, map_pow, eval_X, thetaConstantsAndValues, Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (mul_ne_zero hm (pow_ne_zero _ hb)) (pow_ne_zero _ hZSpec)

end ArithmeticCore.AbelianHeights2
