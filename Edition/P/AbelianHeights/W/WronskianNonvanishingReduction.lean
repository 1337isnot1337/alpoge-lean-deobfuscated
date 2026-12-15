/- Reading edition
Proves Wronskian-type determinants stay zero under invertible linear substitutions with
scalar and common exponential factors, then combines differentiability of theta series to
reduce Wronskian nonvanishing to the stated hypotheses.
-/

module

public import P.AbelianHeights.T.ThetaWronskianAndImageClosure

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private def valueDerivativeMatrix (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t => t.elim (f s z) fun j => fderiv ℂ (f s) z (Pi.single j 1)

private theorem clm_mulVec_single_expand (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (j : Fin g) : ℓ (A *ᵥ Pi.single j 1) = ∑ k, ℓ (Pi.single k 1) * A k j := by
  have hColExpand : A *ᵥ Pi.single j 1 = ∑ k, A k j • (Pi.single k 1 : Fin g → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hColExpand, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private def optionBlockDiagOne (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  (fromBlocks A 0 0 (1 : Matrix PUnit.{1} PUnit.{1} ℂ)).submatrix
    (Equiv.optionEquivSumPUnit.{0} (Fin g)) (Equiv.optionEquivSumPUnit.{0} (Fin g))

private theorem det_option_block_diag_one (A : Matrix (Fin g) (Fin g) ℂ) : (optionBlockDiagOne A).det = A.det := by
  rw [optionBlockDiagOne, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]

private theorem wronskian_det_zero_of_linear_change (f h : Option (Fin g) → (Fin g → ℂ) → ℂ)
    (e : (Fin g → ℂ) → ℂ) (ζ : Option (Fin g) → ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hA : IsUnit A.det) (hf : ∀ s, DifferentiableAt ℂ (f s) z)
    (hh : ∀ s, DifferentiableAt ℂ (h s) (A *ᵥ z)) (he : DifferentiableAt ℂ e z)
    (heq : ∀ s w, h s (A *ᵥ w) = ζ s * (e w * f s w)) (h0 : (valueDerivativeMatrix f z).det = 0) :
    (valueDerivativeMatrix h (A *ᵥ z)).det = 0 := by
  let L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ w, L w = A *ᵥ w := fun w => rfl
  have hderiv : ∀ s, (fderiv ℂ (h s) (A *ᵥ z)).comp L =
      ζ s • (e z • fderiv ℂ (f s) z + f s z • fderiv ℂ e z) := by
    intro s
    have h1 : HasFDerivAt (fun w => h s (L w)) ((fderiv ℂ (h s) (A *ᵥ z)).comp L) z :=
      (hh s).hasFDerivAt.comp z L.hasFDerivAt
    have h2 : HasFDerivAt (fun w => ζ s * (e w * f s w))
        (ζ s • (e z • fderiv ℂ (f s) z + f s z • fderiv ℂ e z)) z :=
      (he.hasFDerivAt.mul (hf s).hasFDerivAt).const_mul (ζ s)
    have hComposeEq : (fun w => h s (L w)) = fun w => ζ s * (e w * f s w) := by
      funext w
      rw [hL, heq]
    rw [hComposeEq] at h1
    exact h1.unique h2
  let C : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun u t =>
    u.elim (t.elim (e z) fun j => fderiv ℂ e z (Pi.single j 1))
      fun k => t.elim 0 fun j => if k = j then e z else 0
  have hMatrixEq : valueDerivativeMatrix h (A *ᵥ z) * optionBlockDiagOne A =
      diagonal ζ * (valueDerivativeMatrix f z * C) := by
    ext s t
    rw [diagonal_mul]
    cases t with
    | none =>
      simp [valueDerivativeMatrix, optionBlockDiagOne, C, Matrix.mul_apply, Fintype.sum_option, heq, mul_comm]
    | some j =>
      have hj := congrArg (fun ℓ : (Fin g → ℂ) →L[ℂ] ℂ => ℓ (Pi.single j 1)) (hderiv s)
      simp only [ContinuousLinearMap.comp_apply, hL, clm_mulVec_single_expand] at hj
      simp [valueDerivativeMatrix, optionBlockDiagOne, C, Matrix.mul_apply, Fintype.sum_option, hj]
      ring
  have hDetEq := congrArg Matrix.det hMatrixEq
  rw [det_mul, det_mul, det_mul, h0, zero_mul, mul_zero, det_option_block_diag_one] at hDetEq
  exact (mul_eq_zero.mp hDetEq).resolve_right hA.ne_zero

private theorem differentiableAt_thetaSeries (hAux44 : PerturbedThetaSmoothness) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (c : ThetaCharacteristic g M) (z : Fin g → ℂ) :
    DifferentiableAt ℂ (fun w => thetaSeries M τ w c) z := by
  obtain ⟨ε, hε, -, hc⟩ := hAux44 g M τ hτ
  have hmem : Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) ∈
      nhds ((0 : SymmetricIndex g → ℂ), z) :=
    (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self hε, Set.mem_univ z⟩
  have hd := ((hc c).contDiffAt hmem).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℂ (fun w : Fin g → ℂ => ((0 : SymmetricIndex g → ℂ), w)) z :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have := hd.comp z hp
  simpa [Function.comp_def, perturbedPeriod] using this

private theorem differentiable_quadratic_exp_mul (s : ℂ) (N : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun w : Fin g → ℂ => s * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
  simp only [dotProduct, mulVec]
  fun_prop

theorem wronskian_nonvanishing_reduction : WronskianNonvanishingReduction := by
  intro hS hR hT hAux44 hInterp g
  obtain ⟨c, hc, hReductionBound⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := hInterp g c hc
  refine ⟨2 * max M₁ 1, by positivity, fun M hM hdvd τ hτ z => ?_⟩
  have hM2 : 2 ∣ M := dvd_trans (dvd_mul_right 2 _) hdvd
  have hle : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨γ, hγ, hReduced⟩ := hReductionBound τ hτ
  have hSiegel : sourceSiegel (symplecticAction2 γ τ) := (hS g γ hγ τ hτ).2.1
  obtain ⟨π, ζ, -, -, hTransform⟩ := hT g M hM2 γ hγ
  obtain ⟨s, A, N, -, hA, hExpansion⟩ := hTransform τ hτ
  obtain ⟨J, hJBound⟩ := hM₁ M hle _ hSiegel hReduced (A *ᵥ z)
  refine ⟨fun u => π.symm (J u), fun h0 => hJBound ?_⟩
  exact wronskian_det_zero_of_linear_change (fun u w => thetaSeries M τ w (π.symm (J u)))
    (fun u w => thetaSeries M (symplecticAction2 γ τ) w (J u))
    (fun w => s * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w))) (fun u => ζ (π.symm (J u))) A z hA
    (fun u => differentiableAt_thetaSeries hAux44 hτ _ z)
    (fun u => differentiableAt_thetaSeries hAux44 hSiegel _ _)
    ((differentiable_quadratic_exp_mul s N) z)
    (fun u w => by
      have hw := hExpansion w (π.symm (J u))
      rw [Equiv.apply_symm_apply] at hw
      rw [hw]
      ring) h0

end ArithmeticCore.AbelianHeights2
