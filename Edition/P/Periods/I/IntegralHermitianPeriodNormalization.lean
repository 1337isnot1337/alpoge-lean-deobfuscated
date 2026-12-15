/- Reading edition
Constructs period coordinates for a positive definite Hermitian form with integral
imaginary pairing, recovering the standard symplectic pairing and bounding the lattice
between two integral grids.
-/

import P.Periods.P.PolarizedPeriodMatrixNormalForm
import P.Periods.C.CyclotomicAndPeriodGaloisActions
import P.AdditionalResults.T.ThetaDataAndBihomogeneousAddition
import P.AdditionalResults.T.ThetaMultipliersAndHermitianCorrections

namespace PeriodLatticeRealization.ConcreteEstimates.ThetaUniformizationExists

open Transcendence.K Matrix
open scoped ComplexOrder

private theorem im_pairing_eq_gram_dot_product {g : ℕ} {κ : Type} [Fintype κ] (H : Matrix (Fin g) (Fin g) ℂ)
    (P : Matrix (Fin g) κ ℂ) (x y : κ → ℝ) :
    (ThetaArithmetic.T.hermitianForm H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im =
      y ⬝ᵥ (Pᴴ * H * P).map Complex.im *ᵥ x := by
  have hs : star (fun i => (y i : ℂ)) = fun i => (y i : ℂ) := funext fun i => by simp
  rw [ThetaArithmetic.T.hermitianForm, star_mulVec, hs, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp [dotProduct, mulVec, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

theorem exists_symplectic_period_coordinates {g : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : ThetaArithmetic.T.IsFullLattice2 Λ) {H : Matrix (Fin g) (Fin g) ℂ}
    (pos : H.PosDef) (int : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (ThetaArithmetic.T.hermitianForm H l l').im = n) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (k : ℕ), CellAssignment Ω ∧ N.det ≠ 0 ∧ k ≠ 0 ∧
      (∀ a, N *ᵥ remaining_condition Ω a ∈ Λ → ∃ l, a = localShiftPoint l) ∧ (∀ l, N *ᵥ remaining_condition Ω (k • localShiftPoint l) ∈ Λ) ∧
      ∀ a b, (ThetaArithmetic.T.hermitianForm H (N *ᵥ remaining_condition Ω a) (N *ᵥ remaining_condition Ω b)).im = sym a b := by
  have := hΛ.1
  obtain ⟨P, j, hj, mem⟩ := exists_period_matrix_of_lattice Λ hΛ.2
  have basis (a : symplecticIndex g) : P *ᵥ (fun i => ((Pi.single a (1 : ℝ) : symplecticIndex g → ℝ) i : ℂ)) ∈ Λ :=
    (mem _).2 ⟨Pi.single a 1, congrArg _ (funext fun i => by by_cases h : i = a <;> simp [h])⟩
  choose D hD using fun a b => int _ (basis a) _ (basis b)
  let E : Matrix (symplecticIndex g) (symplecticIndex g) ℤ := of D
  have hE (x y : symplecticIndex g → ℝ) :
      x ⬝ᵥ E.map ((↑) : ℤ → ℝ) *ᵥ y = (ThetaArithmetic.T.hermitianForm H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im := by
    have e : E.map ((↑) : ℤ → ℝ) = ((Pᴴ * H * P).map Complex.im)ᵀ := by
      ext a b
      have := hD a b
      rw [im_pairing_eq_gram_dot_product] at this
      simpa [E, mulVec_single_one, transpose_apply] using this.symm
    rw [im_pairing_eq_gram_dot_product, e, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have alt : Eᵀ = -E := by
    ext a b
    have := hD b a
    rw [ThetaArithmetic.T.ThetaMultiplierCorrection.hermitian_pair_swap pos.1, Complex.conj_im, hD a b] at this
    simp only [transpose_apply, neg_apply, E, of_apply]
    exact_mod_cast this.symm
  have hPJ (x : symplecticIndex g → ℝ) :
      (P *ᵥ fun i => ((j *ᵥ x) i : ℂ)) = Complex.I • (P *ᵥ fun i => (x i : ℂ)) := by
    rw [← smul_mulVec, ← hj.1, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  have hDotForm (x y : symplecticIndex g → ℝ) : x ⬝ᵥ (jᵀ * E.map ((↑) : ℤ → ℝ)) *ᵥ y =
      (ThetaArithmetic.T.hermitianForm H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).re := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hE, hPJ]
    simp [ThetaArithmetic.T.hermitianForm, mulVec_smul, dotProduct_smul]
  have hReSymm (z y : Fin g → ℂ) : (ThetaArithmetic.T.hermitianForm H y z).re = (ThetaArithmetic.T.hermitianForm H z y).re := by
    rw [ThetaArithmetic.T.ThetaMultiplierCorrection.hermitian_pair_swap pos.1, Complex.conj_re]
  have posDef_of_small_params : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef := by
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x x0 => ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext a b
      have := hDotForm (Pi.single b 1) (Pi.single a 1)
      rw [hReSymm, ← hDotForm] at this
      simpa [mulVec_single_one, transpose_apply] using this
    · rw [star_trivial, hDotForm]
      have z : (P *ᵥ fun i => (x i : ℂ)) ≠ 0 := fun h => x0 (hj.2.1 (h.trans ((mulVec_zero P).symm.trans (congrArg _ (funext fun i => by simp)))))
      exact (Complex.pos_iff.1 ((posDef_iff_dotProduct_mulVec.1 pos).2 z)).1
  obtain ⟨Ω, N, C, hOmegaSpec, hN, hP, hC⟩ := exists_polarized_period_normal_form hj alt posDef_of_small_params
  have det := posDef_of_small_params.det_pos.ne'
  have cast (X : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have hDetNe : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨Q, hper⟩ := hOmegaSpec.exists_differential_equiv_rat
  let T : (symplecticIndex g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ remaining_condition Ω (T x) = P *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, remaining_condition]
    congr 3 <;> exact funext fun i => by simp [T, hcLe2, mulVec, dotProduct]
  have hTEq (m : symplecticIndex g → ℤ) : T (fun i => m i) = localShiftPoint ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, localShiftPoint, mulVec, dotProduct]
  have basisCombination_injective_zmod : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let φ : V (Fin g) →+ (Fin g → ℂ) := N.mulVecLin.toAddMonoidHom.comp Q.toLinearEquiv.toAddMonoidHom
  have hφ (a) : φ a = N *ᵥ remaining_condition Ω a := by rw [← hper]; rfl
  have hLatticeMem (m : symplecticIndex g → ℤ) : N *ᵥ remaining_condition Ω (T fun i => m i) ∈ Λ := by
    rw [hT]
    exact (mem _).2 ⟨m, by simp⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have hTSurj : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp
    (mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 hDetNe)).isUnit))
  refine ⟨Ω, N, C.det.natAbs, hOmegaSpec, hN, Int.natAbs_ne_zero.2 hDetNe, fun a ha => ?_, fun l => ?_, fun a b => ?_⟩
  · obtain ⟨m, hm⟩ := (mem _).1 ha
    refine ⟨_, (Q.injective ?_).trans (hTEq m)⟩
    rw [hper]
    exact basisCombination_injective_zmod (by rw [hm, hT]; simp)
  · have h := hLatticeMem (C.adjugate *ᵥ Sum.elim l.1 l.2)
    rw [hTEq, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      show localShiftPoint _ = C.det • localShiftPoint l by ext <;> simp [localShiftPoint], ← hφ, map_zsmul] at h
    rw [← hφ, map_nsmul]
    rcases Int.natAbs_eq C.det with e | e
    · rwa [e, natCast_zsmul] at h
    · rwa [e, neg_smul, natCast_zsmul, neg_mem_iff] at h
  · obtain ⟨x, rfl⟩ := hTSurj a
    obtain ⟨y, rfl⟩ := hTSurj b
    rw [hT, hT, hsym, hE]

end PeriodLatticeRealization.ConcreteEstimates.ThetaUniformizationExists
