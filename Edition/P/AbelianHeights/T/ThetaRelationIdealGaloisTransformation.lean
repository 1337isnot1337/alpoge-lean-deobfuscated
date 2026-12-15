/- Reading edition
Characterizes membership in the complex theta relation ideal by vanishing of theta
function evaluations and uses ring automorphism compatibility of evaluation to prove the
projective-to-automorphic theta transformation statement.
-/

module
public import P.AbelianHeights.T.ThetaAutomorphismReductionStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private lemma mem_twistedThetaIdeal_iff (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M) ℂ) :
    P ∈ thetaRelationIdeal2 ℂ (RingHom.id ℂ) τ M σ ε ↔
      ∀ z, eval (fun c => ε c * thetaSeries M τ z (σ c)) P = 0 := by
  rw [thetaRelationIdeal2, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ :=
    RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => ε c * thetaSeries M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
      (fun c z => ε c * thetaSeries M τ z (σ c)) P) z =
        eval (fun c => ε c * thetaSeries M τ z (σ c)) P := h
  rw [Pi.zero_apply, h']

private lemma mem_relationIdeal_trivial_iff (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M) ℂ) :
    P ∈ thetaRelationIdeal2 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) ↔
      ∀ z, eval (fun c => thetaSeries M τ z c) P = 0 := by
  rw [mem_twistedThetaIdeal_iff]
  simp only [one_mul, Equiv.refl_apply]

private lemma ringHom_eval_map2 (φ : ℂ →+* ℂ) (x : ThetaCharacteristic g M → ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M) ℂ) :
    φ (eval x P) = eval (fun c => φ (x c)) (P.map φ) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem projective_to_aut_theta_transformation : ProjectiveToAutThetaTransformation := by
  intro hhom hprime hThird hFourth indep_of_prime g M hM hg hM2 hMemTau hFiberSum φ k hk hφ σ hσ τ hτ
  obtain ⟨τ', κ, hτ', hKappa, hExistsRep⟩ := hFiberSum φ k hk hφ σ hσ τ hτ
  set ε : ThetaCharacteristic g M → ℂ := galoisTwistPhase M k
  have hPolyMap3 : ∀ P : MvPolynomial (ThetaCharacteristic g M) ℂ,
      (∀ z, eval (fun c => ε c * thetaSeries M τ' z (σ c)) (P.map (φ : ℂ →+* ℂ)) = 0) →
        ∀ z, eval (fun c => thetaSeries M τ z c) P = 0 := by
    intro P hP z
    obtain ⟨r, z', hRepEq⟩ := hExistsRep z
    have h0 := hhom g M τ' σ ε hg hM hτ' (P.map (φ : ℂ →+* ℂ)) hP r z'
    rw [← hRepEq] at h0
    have h1 : (φ : ℂ →+* ℂ) (eval (fun c => thetaSeries M τ z c) P) = 0 := by
      rw [ringHom_eval_map2]
      exact h0
    exact (map_eq_zero_iff (φ : ℂ →+* ℂ) φ.injective).1 h1
  refine ⟨τ', κ, hτ', hKappa, fun P => ⟨?_, hPolyMap3 P⟩⟩
  set I := thetaRelationIdeal2 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) with hI
  set J := thetaRelationIdeal2 ℂ (RingHom.id ℂ) τ' M σ ε
  have hJI : J ≤ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I := by
    intro Q hQ
    have hMapSymm : (Q.map (φ.symm : ℂ →+* ℂ)).map (φ : ℂ →+* ℂ) = Q := by
      rw [MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ :=
        RingHom.ext fun a => φ.apply_symm_apply a
      rw [this, MvPolynomial.map_id]
    have hmem : Q.map (φ.symm : ℂ →+* ℂ) ∈ I := by
      rw [hI, mem_relationIdeal_trivial_iff]
      apply hPolyMap3
      rw [hMapSymm]
      exact (mem_twistedThetaIdeal_iff τ' σ ε Q).1 hQ
    rw [← hMapSymm]
    exact Ideal.mem_map_of_mem _ hmem
  have hIp : I.IsPrime := hprime g M τ (Equiv.refl _) (fun _ => 1) hτ
  have hJPrime : J.IsPrime := hprime g M τ' σ ε hτ'
  have hPrimeMap : (Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I).IsPrime := by
    have := Ideal.map_isPrime_of_equiv (MvPolynomial.mapEquiv (ThetaCharacteristic g M) φ) (I := I)
    exact this
  have hind := indep_of_prime (ThetaCharacteristic g M) φ I (g + 1)
    (hThird g M τ (Equiv.refl _) (fun _ => 1) hg hM2 hMemTau hτ (fun _ => one_ne_zero)).1
  have hnot := (hThird g M τ' σ ε hg hM2 hMemTau hτ' (fun c => Complex.exp_ne_zero _)).2
  have heq : J = Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
    hFourth (ThetaCharacteristic g M) J _ (g + 1) hJPrime hPrimeMap hJI hind hnot
  intro hP
  have hPMem : P ∈ I := by
    rw [hI, mem_relationIdeal_trivial_iff]
    exact hP
  have hPJ : P.map (φ : ℂ →+* ℂ) ∈ J := by
    rw [heq]
    exact Ideal.mem_map_of_mem _ hPMem
  exact (mem_twistedThetaIdeal_iff τ' σ ε _).1 hPJ

end ArithmeticCore.AbelianHeights2
