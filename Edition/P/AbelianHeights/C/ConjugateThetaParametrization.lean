/- Reading edition
Shows how evaluating a permuted and rescaled polynomial substitution matches rescaled
point evaluation, and uses this to transfer theta parametrizations along a field
automorphism to conjugate period data.
-/

module
public import P.AbelianHeights.T.TwistedThetaModelInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private theorem mem_theta_ideal_iff_forall_eval_eq_zero {g : ℕ} {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (ThetaCharacteristic g M) L) :
    P ∈ thetaRelationIdeal L i τ M ↔ ∀ z, eval₂ i (fun c => thetaSeries M τ z c) P = 0 := by
  unfold thetaRelationIdeal
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => thetaSeries M τ z c) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := by
    ext a; rfl
  rw [hc] at h
  simp only [coe_eval₂Hom, Pi.zero_apply]
  exact iff_of_eq (congrArg (fun x => x = 0) h)

private theorem eval_aeval_twisted_permutation {g M : ℕ} (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (P : MvPolynomial (ThetaCharacteristic g M) ℂ)
    (v : ThetaCharacteristic g M → ℂ) :
    eval v (aeval (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P) =
      eval (fun c' => (ε (σ.symm c'))⁻¹ * v (σ.symm c')) P := by
  rw [aeval_def, algebraMap_eq]
  show eval v (eval₂ C _ P) = _
  rw [show eval v (eval₂ C (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P) =
      eval₂ ((eval v).comp C) ((eval v) ∘ fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P from
    MvPolynomial.eval₂_comp_left _ _ _ _]
  have hc : (eval v).comp C = RingHom.id ℂ := by ext a; simp
  rw [hc]
  congr 1
  funext c'
  simp

theorem conjugate_parametrization_transfer : conjugateParametrizationTransfer := by
  intro g M L _ i s φ τ τ' σ ε hε hVanish hExpansion hiff hclosed F _ _ ρ hcone p hp hKer
  set p' : ThetaCharacteristic g M → ℂ := fun c' => p (σ.symm c') / ε (σ.symm c') with hScale19
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp
    funext c
    have := congrFun h0 (σ c)
    simp only [hScale19, Equiv.symm_apply_apply, Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (hε c)
  have hCompEq : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hVanish
  have hEvalZero : ∀ P ∈ thetaRelationIdeal ℂ (RingHom.id ℂ) τ' M, eval p' P = 0 := by
    intro P hP
    rw [mem_theta_ideal_iff_forall_eval_eq_zero] at hP
    set P₁ := aeval (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P with hP₁
    have hP1Vanish : ∀ z, eval (twistedThetaVector M τ' σ ε z) P₁ = 0 := by
      intro z
      rw [hP₁, eval_aeval_twisted_permutation]
      have hWitness : (fun c' => (ε (σ.symm c'))⁻¹ * twistedThetaVector M τ' σ ε z (σ.symm c')) =
          fun c' => thetaSeries M τ' z c' := by
        funext c'
        simp only [twistedThetaVector, Equiv.apply_symm_apply]
        rw [← mul_assoc, inv_mul_cancel₀ (hε _), one_mul]
      rw [hWitness]
      exact hP z
    have hEvalEq25 : eval p P₁ = eval p' P := by
      rw [hP₁, eval_aeval_twisted_permutation]
      have hWitness : (fun c' => (ε (σ.symm c'))⁻¹ * p (σ.symm c')) = p' := by
        funext c'
        simp only [hScale19, div_eq_mul_inv, mul_comm]
      rw [hWitness]
    set P₂ := P₁.map (φ.symm : ℂ →+* ℂ) with hP₂
    have hMapP2 : P₂.map (φ : ℂ →+* ℂ) = P₁ := by
      rw [hP₂, MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
        ext x; simp
      rw [this, map_id]
    have hP2Mem2 : P₂ ∈ thetaRelationIdeal ℂ (RingHom.id ℂ) τ M := by
      rw [mem_theta_ideal_iff_forall_eval_eq_zero]
      have := (hiff P₂).mpr (by rw [hMapP2]; exact hP1Vanish)
      intro z
      exact this z
    rw [← hExpansion] at hP2Mem2
    have hP1Mem2 : P₁ ∈ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (thetaRelationIdeal L i τ M)) := by
      rw [← hMapP2]
      exact Ideal.mem_map_of_mem _ hP2Mem2
    have hle : Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (thetaRelationIdeal L i τ M)) ≤
          RingHom.ker (eval p) := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro Q hQ
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      rw [MvPolynomial.map_map, hCompEq, eval_map]
      exact hKer Q (hcone ▸ hQ)
    have := hle hP1Mem2
    rw [RingHom.mem_ker, hEvalEq25] at this
    exact this
  obtain ⟨z, κ, hκ, hz⟩ := hclosed p' hp' hEvalZero
  refine ⟨z, κ, hκ, ?_⟩
  funext c
  have h := hz (σ c)
  simp only [hScale19, Equiv.symm_apply_apply] at h
  rw [div_eq_iff (hε c)] at h
  simp only [Pi.smul_apply, smul_eq_mul, twistedThetaVector]
  rw [h]
  ring

end ArithmeticCore.AbelianHeights2
