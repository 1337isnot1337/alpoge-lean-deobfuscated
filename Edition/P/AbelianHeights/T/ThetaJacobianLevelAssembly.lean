/- Reading edition
Combines weighted homogeneity, specialization of theta constants and coefficient descent
with the assumed transformation results to obtain the theta Jacobian conclusion at
sufficiently divisible levels.
-/

module
public import P.AbelianHeights.T.ThetaJacobianIdentityReductions

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private theorem eval2Hom_apply_pointwise {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (P : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f P z = eval₂ i (fun c => f c z) P := by
  have h := map_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f
    (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [hc] at h
  exact h

private theorem mem_thetaRelationIdeal_iff {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (ThetaCharacteristic g M) L) :
    P ∈ thetaRelationIdeal L i τ M ↔ ∀ z, eval₂ i (fun c => thetaSeries M τ z c) P = 0 := by
  unfold thetaRelationIdeal
  rw [RingHom.mem_ker]
  constructor
  · intro h z
    have hz := congrFun h z
    rw [eval2Hom_apply_pointwise] at hz
    exact hz
  · intro h
    funext z
    rw [eval2Hom_apply_pointwise]
    exact h z

private theorem rho_ne_zero_of_theta_eval_ne_zero {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} (hρ : isThetaRealization L i τ M F ρ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ)
    (hz : eval₂ i (fun c => thetaSeries M τ z c) P ≠ 0) : ρ P ≠ 0 := by
  intro h
  have hmem : P ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
  rw [hρ, mem_thetaRelationIdeal_iff] at hmem
  exact hz (hmem z)

private theorem eval_specialize_theta_constants {L : Type} [Field L] (i : L →+* ℂ)
    (y : ThetaCharacteristic g M → L) (v : ThetaCharacteristic g M → ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) L) :
    eval₂ i v (specializeThetaConstants y P) = eval₂ i (Sum.elim (i ∘ y) v) P := by
  unfold specializeThetaConstants
  rw [aeval_eq_bind₁, ← coe_eval₂Hom, eval₂Hom_bind₁, coe_eval₂Hom]
  congr 1
  funext c
  cases c <;> simp

private theorem eval_scale_left_of_weighted_hom {σ τ L : Type} [CommSemiring L] (i : L →+* ℂ) (κ : ℂ)
    (u : σ → ℂ) (v : τ → ℂ) (P : MvPolynomial (σ ⊕ τ) L) (d : ℕ)
    (hP : P.IsWeightedHomogeneous (Sum.elim (fun _ => 1) fun _ => 0) d) :
    eval₂ i (Sum.elim (κ • u) v) P = κ ^ d * eval₂ i (Sum.elim u v) P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [eval₂_monomial, eval₂_monomial, Finsupp.prod, Finsupp.prod]
  have key : ∀ x, Sum.elim (κ • u) v x ^ m x =
      κ ^ (m x * Sum.elim (fun _ => 1) (fun _ => 0) x) * Sum.elim u v x ^ m x := by
    intro x
    cases x with
    | inl a => simp [mul_pow]
    | inr b => simp
  rw [Finset.prod_congr rfl fun x _ => key x, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ x ∈ m.support, m x * Sum.elim (fun _ => 1) (fun _ => 0) x = d := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hsum]
  ring

private theorem homogeneous_specialize_theta_constants {L : Type} [Field L] (y : ThetaCharacteristic g M → L)
    (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) L) (e : ℕ)
    (hP : P.IsWeightedHomogeneous (thetaValueWeight g M) e) :
    (specializeThetaConstants y P).IsHomogeneous e := by
  classical
  unfold specializeThetaConstants
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, Finsupp.prod]
  have hSupportProd : (∏ x ∈ m.support, (Sum.elim (fun c => C (y c)) X x :
      MvPolynomial (ThetaCharacteristic g M) L) ^ m x).IsHomogeneous
        (∑ x ∈ m.support, thetaValueWeight g M x * m x) := by
    refine IsHomogeneous.prod _ _ _ fun x _ => ?_
    cases x with
    | inl c => simpa [thetaValueWeight] using (isHomogeneous_C _ (y c)).pow (m (Sum.inl c))
    | inr c => simpa [thetaValueWeight] using (isHomogeneous_X L c).pow (m (Sum.inr c))
  have hsum : ∑ x ∈ m.support, thetaValueWeight g M x * m x = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul, mul_comm]
  rw [hsum] at hSupportProd
  simpa [algebraMap_eq] using hSupportProd.C_mul (P.coeff m)

private theorem exists_map_eq_of_coeff_mem_range {σ L : Type} [Field L] (i : L →+* ℂ) (A : MvPolynomial σ ℂ)
    (hA : ∀ m, A.coeff m ∈ i.range) : ∃ A' : MvPolynomial σ L, A'.map i = A := by
  classical
  have h : A ∈ Set.range (MvPolynomial.map i) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact RingHom.mem_range.mp (hA m)
  exact h

private theorem weighted_homogeneous_of_map {σ L : Type} [Field L] (i : L →+* ℂ) {w : σ → ℕ}
    {n : ℕ} {P : MvPolynomial σ L} (h : (P.map i).IsWeightedHomogeneous w n) :
    P.IsWeightedHomogeneous w n := by
  intro m hm
  apply h
  rw [coeff_map]
  exact (map_ne_zero i).mpr hm

private theorem exists_nonzero_theta_constant {T : Finset (ThetaCharacteristic g M)}
    (τ : Matrix (Fin g) (Fin g) ℂ) (hT : isCompleteCharacteristicSystem M T)
    (h : eval (thetaConstantVector M τ) (characteristicMonomial T) ≠ 0) : ∃ c, thetaConstant M τ c ≠ 0 := by
  have h0 : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨Nat.zero_lt_two, Nat.zero_lt_two⟩
  obtain ⟨c, hc, -⟩ := hT.2.2.2 h0
  refine ⟨c, ?_⟩
  simp only [characteristicMonomial, map_prod, eval_X] at h
  exact (Finset.prod_ne_zero_iff.mp h) c hc

theorem theta_jacobian_assembly_reduction : thetaJacobianAssemblyReduction := by
  intro hExistsE hT2 hMod hIndep hTB hExistsM2 hNAux hCubeBound hcyc hLimit hMemJ hTransform _ g
  obtain ⟨M₁, hM₁, hMOneSpec⟩ := hExistsE g
  obtain ⟨M₂, hM₂, hMTwoSpec⟩ := hExistsM2 g
  obtain ⟨M₃, hMThreePos, hMThreeSpec⟩ := hMemJ g
  refine ⟨M₁ * M₂ * M₃ * 4, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM₁ hM₂) hMThreePos) (by norm_num),
    fun M hM hdvd => ?_⟩
  have h1 : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * 4, by ring⟩ hdvd
  have h2 : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * 4, by ring⟩ hdvd
  have h3 : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * 4, by ring⟩ hdvd
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  intro τ hτ L _ _ i y hy hζ F _ _ ρ hρ
  obtain ⟨I, hI⟩ := hMThreeSpec M hM h3 τ hτ 0
  obtain ⟨T, hT, hTTransform⟩ := hTransform g M hM h4 τ hτ
  obtain ⟨b, hb⟩ := exists_nonzero_theta_constant τ hT hTTransform
  obtain ⟨A, B, d, e, hAK, hBK, hA, hB, hABRelation, z₁, hEvalBNeZero, hZOneSpec⟩ := hMOneSpec M hM h1 τ hτ I b hb ⟨0, hI⟩
  have hrhs : (2 * Real.pi * Complex.I) ^ g * eval (thetaConstantsAndValues M τ z₁) A *
      thetaConstant M τ b ^ 2 * thetaSeries M τ z₁ (I none) ^ (g + 1) ≠ 0 := by
    rw [← hABRelation τ hτ z₁]
    exact mul_ne_zero hEvalBNeZero hZOneSpec
  have hEvalANeZero : eval (thetaConstantsAndValues M τ z₁) A ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  have hc₀ : thetaSeries M τ z₁ (I none) ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  obtain ⟨⟨ζ', hζ'⟩, -⟩ := hcyc M hM L i i hζ
  obtain ⟨polyA, rfl⟩ := exists_map_eq_of_coeff_mem_range i A fun m => hCubeBound M L i ζ' hζ' _ (hAK m)
  obtain ⟨polyB, rfl⟩ := exists_map_eq_of_coeff_mem_range i B fun m => hCubeBound M L i ζ' hζ' _ (hBK m)
  have hPolyADegrees : IsBihomogeneous polyA d e :=
    ⟨weighted_homogeneous_of_map i hA.1, weighted_homogeneous_of_map i hA.2⟩
  have hPolyBDegrees : IsBihomogeneous polyB d e :=
    ⟨weighted_homogeneous_of_map i hB.1, weighted_homogeneous_of_map i hB.2⟩
  obtain ⟨kappa, hYScale⟩ := hy
  have hsub : ∀ (z : Fin g → ℂ) (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) L),
      P.IsWeightedHomogeneous (thetaConstantWeight g M) d →
      eval (thetaConstantsAndValues M τ z) (P.map i) =
        kappa ^ d * eval₂ i (fun c => thetaSeries M τ z c) (specializeThetaConstants y P) := by
    intro z P hP
    rw [eval_map, eval_specialize_theta_constants, ← eval_scale_left_of_weighted_hom i kappa _ _ P d hP]
    unfold thetaConstantsAndValues
    rw [hYScale]
  have hRhoANeZero : ρ (specializeThetaConstants y polyA) ≠ 0 := by
    refine rho_ne_zero_of_theta_eval_ne_zero hρ _ z₁ fun h => hEvalANeZero ?_
    rw [hsub z₁ polyA hPolyADegrees.1, h, mul_zero]
  have hRhoBNeZero : ρ (specializeThetaConstants y polyB) ≠ 0 := by
    refine rho_ne_zero_of_theta_eval_ne_zero hρ _ z₁ fun h => hEvalBNeZero ?_
    rw [hsub z₁ polyB hPolyBDegrees.1, h, mul_zero]
  have hRhoINoneNeZero : ρ (X (I none)) ≠ 0 :=
    rho_ne_zero_of_theta_eval_ne_zero hρ _ z₁ (by rwa [eval₂_X])
  obtain ⟨z₀, hz₀⟩ := hNAux g M τ hM hτ (zeroCharacteristic hM)
  have hRhoBaseNeZero : ρ (X (zeroCharacteristic hM)) ≠ 0 :=
    rho_ne_zero_of_theta_eval_ne_zero hρ _ z₀ (by rwa [eval₂_X])
  have hyb : y b ≠ 0 := by
    intro h
    apply hb
    rw [hYScale]
    simp [h]
  have hgen := hMTwoSpec M hM h2 τ hτ L i y ⟨kappa, hYScale⟩ hζ
  obtain ⟨x, hx, hXSpec⟩ := hTB g M hM τ hτ L i F ρ hρ hRhoBaseNeZero hgen I ⟨z₁, hZOneSpec⟩
  obtain ⟨m₀, hMZeroSpec, hmf⟩ := hMod g M hM L y F ρ b (specializeThetaConstants y polyA)
    (specializeThetaConstants y polyB) e x (homogeneous_specialize_theta_constants y polyA e hPolyADegrees.2)
    (homogeneous_specialize_theta_constants y polyB e hPolyBDegrees.2) hRhoANeZero hRhoBNeZero hyb hRhoBaseNeZero hXSpec
  refine ⟨m₀, fun s k hk hRootAction σ hσ τ' κ hτ' hKappa hTauTransform => ?_⟩
  obtain ⟨φ, hφ⟩ := hLimit L i s
  have hCompEq : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  have hPhiRoot : φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k := by
    rw [← hζ', hφ, hRootAction ζ' hζ']
  have hTSpec := hT2 g M hM φ k hk hPhiRoot σ hσ I b (polyA.map i) (polyB.map i) hAK hBK hABRelation τ' hτ'
  simp only [map_map, hCompEq] at hTSpec
  have hε : ∀ c : ThetaCharacteristic g M, galoisTwistPhase M k c ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hκ : κ ≠ 0 := by
    obtain ⟨T', hT', hTPrimeTransform⟩ := hTransform g M hM h4 τ' hτ'
    obtain ⟨c', hc'⟩ := exists_nonzero_theta_constant τ' hT' hTPrimeTransform
    intro h
    have hc := congrFun hTauTransform (σ.symm c')
    simp only [h, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at hc
    exact mul_ne_zero (hε _) hc' hc
  exact hIndep g M hM L y F ρ m₀ I b polyA polyB d e s τ' σ (galoisTwistPhase M k) κ hPolyADegrees hPolyBDegrees hyb hκ hRhoANeZero hRhoINoneNeZero
    (fun j => by rw [hMZeroSpec j]; exact hx j) hmf hτ' hε hKappa hTauTransform hTSpec

end ArithmeticCore.AbelianHeights2
