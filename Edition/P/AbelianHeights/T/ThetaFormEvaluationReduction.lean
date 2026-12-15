/- Reading edition
Shows that evaluating specialized weighted-homogeneous theta-constant polynomials scales
by κ^d, computes the determinant of theta values and their derivatives as a signed
Jacobian, and assembles the theta-form evaluation reduction.
-/

module
public import P.AbelianHeights.T.ThetaJacobianIdentityReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma eval_scale_left_of_weighted_homogeneous {L : Type} [CommSemiring L] (s : L →+* ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) L) {d : ℕ}
    (hP : P.IsWeightedHomogeneous (thetaConstantWeight g M) d) (κ : ℂ)
    (u v : ThetaCharacteristic g M → ℂ) :
    eval₂ s (Sum.elim (κ • u) v) P = κ ^ d * eval₂ s (Sum.elim u v) P := by
  classical
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← hP (mem_support_iff.mp hn)]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fintype.sum_sum_type, thetaConstantWeight]
  ring

private lemma eval_specialized_theta_form {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (y : ThetaCharacteristic g M → L)
    (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε (specializeThetaConstants y P) z =
      eval₂ s (Sum.elim (s ∘ y) fun c => ε c * thetaSeries M τ z (σ c)) P := by
  unfold evalThetaPolynomial specializeThetaConstants
  rw [aeval_def, ← coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · ext a; simp [MvPolynomial.algebraMap_eq]
  · ext (c | c) <;> simp

private lemma differentiableAt_const_mul_theta (hAn : ThetaSeriesAnalyticity)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (a : ℂ) (c : ThetaCharacteristic g M)
    (z : Fin g → ℂ) : DifferentiableAt ℂ (fun w => a * thetaSeries M τ w c) z :=
  ((hAn g M τ hτ c z (Set.mem_univ _)).differentiableAt).const_mul a

private lemma det_theta_derivative_matrix_eq (hAn : ThetaSeriesAnalyticity) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ)
    (I : Option (Fin g) → ThetaCharacteristic g M) (z : Fin g → ℂ) :
    (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * thetaSeries M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * thetaSeries M τ w (σ (I s))) z (Pi.single k 1)).det =
      (∏ t, ε (I t)) * thetaWronskianDet M τ z (σ ∘ I) := by
  have hThetaMatrix : (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * thetaSeries M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * thetaSeries M τ w (σ (I s))) z (Pi.single k 1)) =
      Matrix.diagonal (fun s => ε (I s)) * Matrix.of fun s t : Option (Fin g) =>
        t.elim (thetaSeries M τ z ((σ ∘ I) s)) fun k =>
          fderiv ℂ (fun w => thetaSeries M τ w ((σ ∘ I) s)) z (Pi.single k 1) := by
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none => simp
    | some k =>
      simp only [Matrix.of_apply, Option.elim_some, Function.comp_apply]
      rw [fderiv_const_mul ((hAn g M τ hτ _ z (Set.mem_univ _)).differentiableAt)]
      simp
  rw [hThetaMatrix, Matrix.det_mul, Matrix.det_diagonal]
  rfl

theorem theta_form_eval_reduction : thetaFormEvalReduction := by
  intro hR hWr hAn g M hM L _ y F _ _ ρ m I b A B d e s τ' σ ε κ hA hB hyb hκ hRhoLeft hRhoRight hRhoAux
    hcoeff hτ hε hVanish32 hconst hIdent3
  have hThetaSumElim : ∀ z, twistedThetaConstantsAndValues M τ' σ ε z =
      Sum.elim (κ • (s ∘ y)) fun c => ε c * thetaSeries M τ' z (σ c) := by
    intro z
    unfold twistedThetaConstantsAndValues
    rw [← hconst]
  have hPolynomialEval : ∀ P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) L,
      P.IsWeightedHomogeneous (thetaConstantWeight g M) d → ∀ z,
      eval (twistedThetaConstantsAndValues M τ' σ ε z) (P.map s) =
        κ ^ d * evalThetaPolynomial s τ' σ ε (specializeThetaConstants y P) z := by
    intro P hP z
    rw [eval_map, hThetaSumElim, eval_scale_left_of_weighted_homogeneous s P hP, eval_specialized_theta_form]
  have hb : ε b * thetaConstant M τ' (σ b) = κ * s (y b) := by
    simpa using congrFun hconst b
  have hRhoMulConst : ρ (specializeThetaConstants y A * C (y b ^ 2)) =
      ρ (specializeThetaConstants y A) * algebraMap L F (y b ^ 2) := by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hRhoNeZero : ρ (specializeThetaConstants y A * C (y b ^ 2)) ≠ 0 := by
    rw [hRhoMulConst]
    exact mul_ne_zero hRhoLeft ((map_ne_zero _).mpr (pow_ne_zero 2 hyb))
  obtain ⟨hRatioProperty, hRhoAux14, -⟩ := hR g M L F ρ s τ' σ ε hτ hε hVanish32 (specializeThetaConstants y B)
    (specializeThetaConstants y A * C (y b ^ 2)) hRhoNeZero
  obtain ⟨hCoordRatioProperty, -, -⟩ := hR g M L F ρ s τ' σ ε hτ hε hVanish32 (X (I none)) (X (I none)) hRhoRight
  have hEventuallyFderiv : ∀ᵐ z, ∀ j : Fin g,
      fderiv ℂ (evalFieldElement s τ' σ ε ρ (ρ (X (I (some j))) / ρ (X (I none)))) z =
        fderiv ℂ (fun w => evalThetaPolynomial s τ' σ ε (X (I (some j))) w /
          evalThetaPolynomial s τ' σ ε (X (I none)) w) z :=
    ae_all_iff.mpr fun j => (hR g M L F ρ s τ' σ ε hτ hε hVanish32 _ _ hRhoRight).2.2
  filter_upwards [hRatioProperty, hRhoAux14, hCoordRatioProperty, hEventuallyFderiv] with z hQz hEq35 hDerivBound hzDist
  have hCoeffRatio : ((m.coeff : thetaFunctionField hM ρ) : F) =
      ρ (specializeThetaConstants y B) / ρ (specializeThetaConstants y A * C (y b ^ 2)) := by
    rw [hcoeff, hRhoMulConst]
  rw [evalThetaPolynomial, eval₂_X] at hDerivBound
  have hW := hWr g (fun t w => ε (I t) * thetaSeries M τ' w (σ (I t))) z
    (fun t => differentiableAt_const_mul_theta hAn hτ _ _ z) hDerivBound
  rw [det_theta_derivative_matrix_eq hAn hτ σ ε I z] at hW
  have hD : (Matrix.of fun j k : Fin g =>
      fderiv ℂ (evalFieldElement s τ' σ ε ρ ((m.coord j : thetaFunctionField hM ρ) : F)) z
        (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g => fderiv ℂ (fun w =>
        ε (I (some j)) * thetaSeries M τ' w (σ (I (some j))) /
          (ε (I none) * thetaSeries M τ' w (σ (I none)))) z (Pi.single k 1)).det := by
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [hRhoAux j, hzDist j]
    simp [evalThetaPolynomial]
  have hEvalScaledA : evalThetaPolynomial s τ' σ ε (specializeThetaConstants y A * C (y b ^ 2)) z =
      evalThetaPolynomial s τ' σ ε (specializeThetaConstants y A) z * s (y b) ^ 2 := by
    simp [evalThetaPolynomial, eval₂_mul]
  have hI := hIdent3 z
  rw [hPolynomialEval B hB.1 z, hPolynomialEval A hA.1 z, hb] at hI
  unfold modelJacobianFunction
  rw [hCoeffRatio, hEq35, hD, hEvalScaledA]
  rw [hEvalScaledA] at hQz
  rw [div_mul_eq_mul_div, div_eq_iff hQz]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hκ) (pow_ne_zero (g + 1) hDerivBound))
  linear_combination (κ ^ d * evalThetaPolynomial s τ' σ ε (specializeThetaConstants y B) z) * hW + hI

end ArithmeticCore.AbelianHeights2
