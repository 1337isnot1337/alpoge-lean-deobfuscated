/- Reading edition
Proves that invertible linear coordinate changes preserve the branch algebra and transport
Laurent branches when the defining form also changes by a unit.
-/

import P.GeometricBounds.L.LaurentDerivativeChainRule

noncomputable section

open scoped LaurentSeries
open MvPolynomial Matrix

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.setup8.LaurentBranchProperties.BranchCells
open ArithmeticCore.MilnorWood2.PlaneCurveHeights

variable {R : Type} [CommRing R]

theorem cross_mulVec_mulVec (M : Matrix (Fin 3) (Fin 3) R) (u v : Fin 3 → R) :
    (M *ᵥ u) ⨯₃ (M *ᵥ v) = M.adjugateᵀ *ᵥ (u ⨯₃ v) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three] <;> ring

theorem pderiv_aeval3 {σ τ : Type} [Fintype σ] (P : MvPolynomial σ R) (v : σ → MvPolynomial τ R)
    (i : τ) : pderiv i (aeval v P) = ∑ j, pderiv i (v j) * aeval v (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_add, mul_add]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply]
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem algebra_map_eq_single_zero2 (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.single 0 r := by
  simp [HahnSeries.algebraMap_apply']

private theorem coeff_algebra_map_mul3 (r : R) (y : R⸨X⸩) (n : ℤ) :
    (algebraMap R R⸨X⸩ r * y).coeff n = r * y.coeff n := by
  rw [algebra_map_eq_single_zero2, HahnSeries.coeff_single_zero_mul]

private theorem derivative_algebraMap_mul (r : R) (y : R⸨X⸩) :
    LaurentSeries.derivative R (algebraMap R R⸨X⸩ r * y) =
      algebraMap R R⸨X⸩ r * LaurentSeries.derivative R y := by
  rw [algebra_map_eq_single_zero2, HahnSeries.single_zero_mul_eq_smul, HahnSeries.single_zero_mul_eq_smul,
    LinearMap.map_smul]

private theorem coeff_matrix_mulVec (M : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → R⸨X⸩) (i : Fin 3) (n : ℤ) :
    ((M.map (algebraMap R R⸨X⸩) *ᵥ X) i).coeff n = (M *ᵥ fun j => (X j).coeff n) i := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three, HahnSeries.coeff_add,
    coeff_algebra_map_mul3]

private theorem aeval_matrix_linear_form {A : Type} [CommRing A] [Algebra R A] (M : Matrix (Fin 3) (Fin 3) R)
    (X : Fin 3 → A) (k : Fin 3) :
    aeval X ((M.map C *ᵥ MvPolynomial.X) k) = (M.map (algebraMap R A) *ᵥ X) k := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

private theorem aeval_matrix_substitution {A : Type} [CommRing A] [Algebra R A]
    (M : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → A) (P : CoordDual R) :
    aeval X (aeval (M.map C *ᵥ MvPolynomial.X) P) = aeval (M.map (algebraMap R A) *ᵥ X) P := by
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
  exact congrArg (fun v => aeval v P) (funext fun k => aeval_matrix_linear_form M X k)

private theorem pderiv_matrix_linear_form (M : Matrix (Fin 3) (Fin 3) R) (j k : Fin 3) :
    pderiv k ((M.map C *ᵥ (MvPolynomial.X : Fin 3 → CoordDual R)) j) = C (M j k) := by
  fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three, pderiv_X]

private theorem matrix_linear_form_isHomogeneous (N : Matrix (Fin 3) (Fin 3) R) (k : Fin 3) :
    ((N.map C *ᵥ (MvPolynomial.X : Fin 3 → CoordDual R)) k).IsHomogeneous 1 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three]
  exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)

private theorem regular_coeff_of_left_inverse {M N : Matrix (Fin 3) (Fin 3) R} (hNM : N * M = 1)
    {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (hy : HasLocalRepresentation X y) :
    HasLocalRepresentation (M.map (algebraMap R R⸨X⸩) *ᵥ X) y := by
  intro l hl
  obtain ⟨n, H, hH, h⟩ := hy (Mᵀ *ᵥ l) (by
    rw [← hl]
    simp only [coeff_matrix_mulVec]
    simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_three]
    ring)
  refine ⟨n, aeval (N.map C *ᵥ MvPolynomial.X) H, ?_, ?_⟩
  · have h1 := hH.aeval _ (matrix_linear_form_isHomogeneous N)
    rwa [one_mul] at h1
  · rw [aeval_matrix_substitution, mulVec_mulVec, ← Matrix.map_mul, hNM,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, ← h]
    congr 2
    simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
      ← HahnSeries.single_zero_mul_eq_smul, algebra_map_eq_single_zero2, ← HahnSeries.C_apply, map_add,
      map_mul]
    ring

private theorem branch_algebra_mulVec_eq (M : GL (Fin 3) R) (X : Fin 3 → R⸨X⸩) :
    regularSubalgebra3 (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = regularSubalgebra3 X := by
  unfold regularSubalgebra3
  congr 1
  ext y
  constructor
  · intro hy
    have := regular_coeff_of_left_inverse (M := (M⁻¹ : GL (Fin 3) R).1) (N := M.1) (Units.mul_inv M) hy
    rwa [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _),
      one_mulVec] at this
  · exact regular_coeff_of_left_inverse (Units.inv_mul M)

theorem laurent_branch_linear_change (G G' : CoordDual R) (x : Fin 3 → R) (X : Fin 3 → R⸨X⸩)
    (ρ : R⸨X⸩) (hb : IsLaurentParametrization2 G x X ρ) (M : GL (Fin 3) R) (c : Rˣ)
    (hG : G = C (c : R) * aeval (M.1.map C *ᵥ MvPolynomial.X) G') :
    regularSubalgebra3 (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = regularSubalgebra3 X ∧
      ∃ ρ', IsLaurentParametrization2 G' (M.1 *ᵥ x) (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) ρ' := by
  refine ⟨branch_algebra_mulVec_eq M X, ?_⟩
  obtain ⟨h0, hc, hRhoBound, hRhoAux, hIdem⟩ := hb
  have hGEvalEq : aeval X G = algebraMap R R⸨X⸩ c * aeval (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) G' := by
    rw [hG, map_mul, aeval_C, aeval_matrix_substitution]
  have hPderivEq : evalGradient G X = algebraMap R R⸨X⸩ c •
      ((M.1.map (algebraMap R R⸨X⸩))ᵀ *ᵥ evalGradient G' (M.1.map (algebraMap R R⸨X⸩) *ᵥ X)) := by
    funext k
    simp only [evalGradient, Pi.smul_apply, smul_eq_mul]
    rw [hG, pderiv_C_mul, pderiv_aeval3]
    simp only [pderiv_matrix_linear_form, map_mul, aeval_C, map_sum, aeval_matrix_substitution]
    simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply]
    rfl
  have hDerivMap : (fun i => LaurentSeries.derivative R ((M.1.map (algebraMap R R⸨X⸩) *ᵥ X) i)) =
      M.1.map (algebraMap R R⸨X⸩) *ᵥ fun i => LaurentSeries.derivative R (X i) := by
    funext i
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, derivative_algebraMap_mul]
  have hDetUnit : IsUnit M.1.det := isUnit_det_of_left_inverse (Units.inv_mul M)
  refine ⟨algebraMap R R⸨X⸩ ((c : R) * M.1.det) * ρ, ?_, fun i => ?_, fun n hn => ?_, ?_, ?_⟩
  · have h1 := congrArg (algebraMap R R⸨X⸩ (↑c⁻¹ : R) * ·) (hGEvalEq.symm.trans h0)
    simpa [← mul_assoc, ← map_mul] using h1
  · refine ⟨?_, fun n hn => ?_⟩
    · rw [coeff_matrix_mulVec]
      congr 1
      funext j
      exact (hc j).1
    · rw [coeff_matrix_mulVec]
      have h2 : (fun j => (X j).coeff n) = 0 := funext fun j => (hc j).2 n hn
      rw [h2, mulVec_zero]
      rfl
  · rw [coeff_algebra_map_mul3, hRhoBound n hn, mul_zero]
  · rw [coeff_algebra_map_mul3]
    exact (c.isUnit.mul hDetUnit).mul hRhoAux
  · rw [hDerivMap, cross_mulVec_mulVec, hIdem, hPderivEq, mulVec_smul, mulVec_smul, mulVec_mulVec, ← transpose_mul,
      mul_adjugate, transpose_smul, transpose_one, smul_mulVec, one_mulVec, smul_smul,
      smul_smul]
    congr 1
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_mul]
    ring

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.setup8.LaurentBranchProperties.BranchCells
