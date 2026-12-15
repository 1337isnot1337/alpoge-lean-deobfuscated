/- Reading edition
Shows that polynomials with coefficients in a fixed subfield vanishing on theta values
still vanish after applying a field automorphism of ℂ combined with a characteristic
permutation and root-of-unity twist.
-/

module
public import P.AbelianHeights.T.ThetaAutomorphismReductionStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private def coeffSubring3 (ι : Type*) (K : Subfield ℂ) : Subring (MvPolynomial ι ℂ) where
  carrier := {R | ∀ m, R.coeff m ∈ K}
  mul_mem' {a b} ha hb m := by
    classical
    rw [coeff_mul]
    exact K.sum_mem fun p _ => K.mul_mem (ha _) (hb _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact K.one_mem
    · exact K.zero_mem
  add_mem' {a b} ha hb m := by
    simpa using K.add_mem (ha m) (hb m)
  zero_mem' m := by
    simp
  neg_mem' {a} ha m := by
    rw [coeff_neg]
    exact K.neg_mem (ha m)

private lemma mem_coeff_subring_iff2 {ι : Type*} {K : Subfield ℂ} {R : MvPolynomial ι ℂ} :
    R ∈ coeffSubring3 ι K ↔ ∀ m, R.coeff m ∈ K :=
  Iff.rfl

private lemma C_mem_seriesOverSubring {ι : Type*} {K : Subfield ℂ} {a : ℂ} (ha : a ∈ K) :
    (C a : MvPolynomial ι ℂ) ∈ coeffSubring3 ι K := by
  classical
  intro m
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact K.zero_mem

private lemma X_mem_seriesOverSubring {ι : Type*} {K : Subfield ℂ} (i : ι) :
    (X i : MvPolynomial ι ℂ) ∈ coeffSubring3 ι K := by
  classical
  intro m
  rw [coeff_X]
  split_ifs
  · exact K.one_mem
  · exact K.zero_mem

private lemma aeval_mem_seriesOverSubring {ι : Type*} {K : Subfield ℂ}
    {s : ι → MvPolynomial ι ℂ} (hs : ∀ i, s i ∈ coeffSubring3 ι K) {R : MvPolynomial ι ℂ}
    (hR : ∀ m, R.coeff m ∈ K) : aeval s R ∈ coeffSubring3 ι K :=
  eval₂_mem (fun m _ => C_mem_seriesOverSubring (hR m)) hs

private def twistSubstitution (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) :
    ThetaCharacteristic g M ⊕ ThetaCharacteristic g M →
      MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ :=
  Sum.elim (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inl (σ.symm c)))
    (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inr (σ.symm c)))

private lemma twist_aeval_inverse (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (hε : ∀ c, ε c ≠ 0)
    (R : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    twistedThetaSubstitution σ ε (aeval (twistSubstitution σ ε) R) = R := by
  have h : (twistedThetaSubstitution σ ε).comp (aeval (twistSubstitution σ ε)) = AlgHom.id ℂ _ := by
    rw [comp_aeval]
    ext i : 1
    rcases i with c | c <;>
    · simp only [twistSubstitution, twistedThetaSubstitution, Sum.elim_inl, Sum.elim_inr, map_mul,
        algHom_C, aeval_X, Equiv.apply_symm_apply, AlgHom.coe_id, id_eq, aeval_X]
      rw [← mul_assoc, algebraMap_eq, ← map_mul, inv_mul_cancel₀ (hε _), map_one, one_mul]
  exact AlgHom.congr_fun h R

private lemma galoisTwist_ne_zero (k : ℕ) (c : ThetaCharacteristic g M) : galoisTwistPhase M k c ≠ 0 :=
  Complex.exp_ne_zero _

private lemma eval_twistSubstitution (φ : ℂ ≃+* ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (R : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    eval (φ ∘ Sum.elim (thetaConstant M τ) (fun c => thetaSeries M τ z c))
      (aeval (twistSubstitution σ ε) R) = eval (untwistedAutThetaPoint φ σ ε τ z) R := by
  have h : (aeval (φ ∘ Sum.elim (thetaConstant M τ) (fun c => thetaSeries M τ z c))).comp
      (aeval (twistSubstitution σ ε)) = aeval (untwistedAutThetaPoint φ σ ε τ z) := by
    rw [comp_aeval]
    congr 1
    funext i
    rcases i with c | c <;>
    · simp only [twistSubstitution, untwistedAutThetaPoint, Sum.elim_inl, Sum.elim_inr, map_mul,
        aeval_C, aeval_X, Function.comp_apply]
      rw [div_eq_mul_inv, mul_comm]
      rfl
  exact AlgHom.congr_fun h R

private lemma galois_twisted_theta_relation_vanishes (hF : CyclotomicEndomorphismAndPhaseClosure) (hM : 0 < M)
    (hT : ThetaIdealTwistInvariance g M hM) (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (hσ : ∀ c, σ c = scaleCharacteristic hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : sourceSiegel τ) (z : Fin g → ℂ)
    (Q : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ)
    (hQ : Q ∈ thetaImageVanishingIdeal g M) (hCoeffMem34 : ∀ m, Q.coeff m ∈ levelSquaredCyclotomicField M) :
    eval (untwistedAutThetaPoint φ σ (galoisTwistPhase M k) τ z) Q = 0 := by
  set ε := galoisTwistPhase M k with hε
  set K := levelSquaredCyclotomicField M
  set U := aeval (twistSubstitution σ ε) Q with hU
  set Q' := U.map (φ.symm : ℂ →+* ℂ) with hQ'
  have hPhiCompSymm : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
    ext x
    simp
  have hs : ∀ i, twistSubstitution σ ε i ∈ coeffSubring3 _ K := by
    intro i
    rcases i with c | c <;>
    · refine Subring.mul_mem _ (C_mem_seriesOverSubring ?_) (X_mem_seriesOverSubring _)
      exact K.inv_mem ((hF g M hM).2 k _)
  have hUK : U ∈ coeffSubring3 _ K := aeval_mem_seriesOverSubring hs hCoeffMem34
  have hCoeffMemKPrime : ∀ m, Q'.coeff m ∈ K := by
    intro m
    rw [hQ', coeff_map]
    exact (hF g M hM).1 _ _ (hUK m)
  have hMappedTransformEqQ : twistedThetaSubstitution σ ε (Q'.map (φ : ℂ →+* ℂ)) = Q := by
    rw [hQ', map_map, hPhiCompSymm, map_id]
    exact twist_aeval_inverse σ ε (galoisTwist_ne_zero k) Q
  have hQPrimeMem : Q' ∈ thetaImageVanishingIdeal g M := by
    rw [hT φ k hk hφ σ hσ Q' hCoeffMemKPrime, hMappedTransformEqQ]
    exact hQ
  have hSumElimMem : Sum.elim (thetaConstant M τ) (fun c => thetaSeries M τ z c) ∈ thetaPointImage g M :=
    ⟨τ, hτ, z, 1, 1, by simp only [one_smul]; rfl⟩
  have h0 : eval (Sum.elim (thetaConstant M τ) (fun c => thetaSeries M τ z c)) Q' = 0 :=
    (mem_vanishingIdeal_iff.1 hQPrimeMem) _ hSumElimMem
  have h1 : φ (eval (Sum.elim (thetaConstant M τ) (fun c => thetaSeries M τ z c)) Q') =
      eval (untwistedAutThetaPoint φ σ ε τ z) Q := by
    rw [hQ', eval_map, ← RingEquiv.coe_toRingHom, eval₂_comp_left, hPhiCompSymm,
      ← eval_twistSubstitution φ σ ε τ z Q]
    rfl
  rw [← h1, h0, map_zero]

theorem galois_conjugate_theta_relations : IdealTwistToPointVanishing := by
  intro hF g M hM hD hT φ k hk hφ σ hσ τ hτ z P hP
  have hPolynomialCondition := hD hM P hP
  have hle : Submodule.span ℂ {Q : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ |
      Q ∈ thetaImageVanishingIdeal g M ∧ ∀ m, Q.coeff m ∈ levelSquaredCyclotomicField M} ≤
      LinearMap.ker (aeval (untwistedAutThetaPoint φ σ (galoisTwistPhase M k) τ z)).toLinearMap := by
    rw [Submodule.span_le]
    rintro Q ⟨hQ, hCoeffMem34⟩
    exact galois_twisted_theta_relation_vanishes hF hM hT φ k hk hφ σ hσ τ hτ z Q hQ hCoeffMem34
  exact hle hPolynomialCondition

end ArithmeticCore.AbelianHeights2
