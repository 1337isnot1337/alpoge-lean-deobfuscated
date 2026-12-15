/- Reading edition
Builds polynomials relating a Wronskian determinant to theta products, shows they vanish
on theta values and derivatives, and transfers such relations under twists and rational
period shifts.
-/

module
public import P.AbelianHeights.T.ThetaDerivativeFourierGaloisCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private def formalValueDerivativeMatrix (I : Option (Fin g) → ThetaCharacteristic g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (ThetaDerivativeIndex g M) ℂ) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def wronskianRelationPoly (I : Option (Fin g) → ThetaCharacteristic g M)
    (b : ThetaCharacteristic g M) (A B : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    MvPolynomial (ThetaDerivativeIndex g M) ℂ :=
  rename Sum.inl B * (formalValueDerivativeMatrix I).det -
    rename Sum.inl A * X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private lemma wronskianRelationPoly_map (φ : ℂ →+* ℂ) (I : Option (Fin g) → ThetaCharacteristic g M)
    (b : ThetaCharacteristic g M) (A B : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    (wronskianRelationPoly I b A B).map φ = wronskianRelationPoly I b (A.map φ) (B.map φ) := by
  have hN : (map φ).mapMatrix (formalValueDerivativeMatrix (M := M) I) = formalValueDerivativeMatrix I := by
    ext s t
    cases t <;> simp [formalValueDerivativeMatrix]
  simp only [wronskianRelationPoly, map_sub, map_mul, map_pow, map_X, map_rename,
    RingHom.map_det, hN]

private lemma eval_wronskianVariableMatrix_det (x : ThetaDerivativeIndex g M → ℂ)
    (I : Option (Fin g) → ThetaCharacteristic g M) :
    eval x (formalValueDerivativeMatrix I).det = (Matrix.of fun s t : Option (Fin g) =>
      t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [formalValueDerivativeMatrix]

private lemma eval_wronskianRelationPoly (x : ThetaDerivativeIndex g M → ℂ)
    (I : Option (Fin g) → ThetaCharacteristic g M) (b : ThetaCharacteristic g M)
    (A B : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    eval x (wronskianRelationPoly I b A B) =
      eval (x ∘ Sum.inl) B * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det -
      eval (x ∘ Sum.inl) A * x (Sum.inl (Sum.inl b)) ^ 2 *
        x (Sum.inl (Sum.inr (I none))) ^ (g + 1) := by
  simp [wronskianRelationPoly, eval_rename, eval_wronskianVariableMatrix_det]

private lemma thetaWronskianDet_eq_normalized (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → ThetaCharacteristic g M) :
    thetaWronskianDet M τ z I = (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
      t.elim (thetaSeries M τ z (I s)) fun j => normalizedThetaDerivative2 M τ z (I s) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (thetaSeries M τ z (I s)) fun j => normalizedThetaDerivative2 M τ z (I s) j
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hWitness : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by simp [v, Fintype.prod_option]
  have hDetEq : thetaWronskianDet M τ z I = (Matrix.of fun s t => v t * N s t).det := by
    rw [thetaWronskianDet]
    congr 1
    ext s t
    cases t with
    | none => simp [v, N]
    | some j =>
      simp only [Matrix.of_apply, Option.elim, v, N, normalizedThetaDerivative2]
      field_simp
  rw [hDetEq, Matrix.det_mul_row, hWitness]

private lemma twisted_thetaWronskianDet_eq (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ)
    (I : Option (Fin g) → ThetaCharacteristic g M) :
    (∏ s, ε (I s)) * thetaWronskianDet M τ z (σ ∘ I) =
      (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * thetaSeries M τ z (σ (I s))) fun j =>
          ε (I s) * normalizedThetaDerivative2 M τ z (σ (I s)) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (thetaSeries M τ z (σ (I s))) fun j => normalizedThetaDerivative2 M τ z (σ (I s)) j
  have hT : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (ε (I s) * thetaSeries M τ z (σ (I s))) fun j =>
        ε (I s) * normalizedThetaDerivative2 M τ z (σ (I s)) j) =
      Matrix.of fun s t => ε (I s) * N s t := by
    ext s t
    cases t <;> simp [N]
  rw [thetaWronskianDet_eq_normalized, hT, Matrix.det_mul_column]
  simp only [Function.comp_apply, N]
  ring

private lemma wronskianRelationPoly_vanishes_on_theta {I : Option (Fin g) → ThetaCharacteristic g M}
    {b : ThetaCharacteristic g M} {A B : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ}
    (h : thetaJacobianIdentity M I b A B) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : sourceSiegel τ)
    (z : Fin g → ℂ) : eval (thetaValuesAndDerivatives M τ z) (wronskianRelationPoly I b A B) = 0 := by
  have h2 : (2 * Real.pi * Complex.I : ℂ) ^ g ≠ 0 :=
    pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have hTauZ := h τ hτ z
  rw [thetaWronskianDet_eq_normalized] at hTauZ
  rw [eval_wronskianRelationPoly]
  apply mul_left_cancel₀ h2
  simp only [thetaValuesAndDerivatives, Function.comp_def, Sum.elim_inl, Sum.elim_inr, thetaConstantsAndValues,
    thetaConstant] at hTauZ ⊢
  linear_combination hTauZ

theorem wronskian_relation_transfer : jacobianTransformOfDerivativeTransform := by
  intro g M hM hGP φ k hk hφ σ hσ I b A B _ _ hAB τ' hτ' z
  have hWitness := hGP φ k hk hφ σ hσ (wronskianRelationPoly I b A B)
    (wronskianRelationPoly_vanishes_on_theta hAB) τ' hτ' z
  rw [wronskianRelationPoly_map, eval_wronskianRelationPoly] at hWitness
  rw [twisted_thetaWronskianDet_eq]
  simp only [twistedThetaValuesAndDerivatives, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    twistedThetaConstantsAndValues] at hWitness ⊢
  linear_combination (2 * Real.pi * Complex.I) ^ g * hWitness
private lemma rational_shift_relation_vanishes {g M : ℕ} (hM : 0 < M) (hSumDecomp2 : thetaDerivativeFourierExpansion g M)
    (hScaleEq24 : thetaMonomialCoeffArithmetic g M) (huniq : exp_series_coeffs_unique g)
    (Q : MvPolynomial (ThetaDerivativeIndex g M) ℂ)
    (hQ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ z, eval (thetaValuesAndDerivatives M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : thetaPolynomialFourierCoeff Q A v = 0 := by
  have hD : 0 < M ^ 2 := pow_pos hM 2
  have h := huniq (M ^ 2) (fun shiftPair3 => thetaPolynomialFourierCoeff Q shiftPair3.1 shiftPair3.2) hD ?_ ?_
  · exact congrFun h (A, v)
  · intro shiftPair3 hAv
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAv
    exact (hScaleEq24 hM m shiftPair3.1 shiftPair3.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hsum⟩ := hSumDecomp2 hM Q τ z hτ
    rw [hQ τ hτ z] at hsum
    exact ⟨hs, hsum⟩

theorem theta_relation_shift_invariant : derivativeGaloisOfFourierCriteria := by
  intro g M hM hSumDecomp2 hScaleEq24 huniq hUniqAux φ k hk hφ σ hσ Q hQ τ' hτ' z
  have h := hUniqAux φ k hk hφ σ hσ Q τ' z hτ'
  simp only [rational_shift_relation_vanishes hM hSumDecomp2 hScaleEq24 huniq Q hQ, map_zero, zero_mul] at h
  exact h.unique hasSum_zero

end ArithmeticCore.AbelianHeights2
