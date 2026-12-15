/- Reading edition
Relates analytic period data to a normalized period matrix, producing an integral
alternating form and a Siegel-domain point whose lattice matches the period lattice of the
abelian variety.
-/

import P.Periods.T.ThetaCertificateCorrespondences
import P.Periods.P.PolarizedPeriodMatrixNormalForm

namespace PeriodLatticeRealization

open Transcendence.K Matrix AbelianVarietyGalois

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g q : ℕ} (F : UniformizationData A e g)

private theorem IsComplexStructure.eq_of_complex_structure_mul_eq {P : Matrix (Fin g) (symplecticIndex g) ℂ} {j B C : Matrix (symplecticIndex g) (symplecticIndex g) ℝ} (h : IsComplexStructure P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i => congrFun₂ e i v)) u

private theorem map_ofReal_mul2 (B C : Matrix (symplecticIndex g) (symplecticIndex g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) := Matrix.map_mul (f := Complex.ofRealHom)

private theorem map_intCast_mul2 (B C : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem map_ofReal_map_intCast (C : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem intCast_map_symplectic_conj (C : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) : (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [map_intCast_mul2, map_intCast_mul2, transpose_map]

private theorem int_matrix_mulVec_injective_of_period {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (symplecticIndex g) (symplecticIndex g) ℤ}
    (hP : N * (periodMatrix Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.periodLattice4.2.1 (by
  have cast (x : symplecticIndex g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem exists_polarization_of_period_eq {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (symplecticIndex g) (symplecticIndex g) ℤ}
    (hP : N * (periodMatrix Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.IsPeriodNormalization Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (symplecticIndex g → ℝ) ≃ₗ[ℝ] V (Fin g) := (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (int_matrix_mulVec_injective_of_period F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) : T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, remaining_condition]
    congr 3 <;> exact funext fun i => by simp [hT, hcLe2, mulVec, dotProduct]
  · ext <;> simp [hT, localShiftPoint, mulVec, dotProduct]
  · rw [intCast_map_symplectic_conj, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem lattice_point_eq_period_mulVec (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    remaining_condition Ω (localShiftPoint l) = periodMatrix Ω *ᵥ fun i => ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, remaining_condition]
  congr 2

theorem UniformizationData.exists_period_normal_form {Γ} (X : ThetaCoverData g q (CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ remaining_condition X.Ω a)) :
    ∃ T E, F.IsPeriodNormalization X.Ω N T E ∧ IsPolarizationForm F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.siegelProof.exists_differential_equiv_rat
  obtain ⟨j, hj, hjSpec⟩ := exists_polarized_complex_structure X.siegelProof
  have first (u : symplecticIndex g) : ∃ c : symplecticIndex g → ℤ, N *ᵥ (periodMatrix X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ remaining_condition X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, lattice_point_eq_period_mulVec X.Ω l ▸ e⟩
  have second (u : symplecticIndex g) : ∃ d : symplecticIndex g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * periodMatrix X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : symplecticIndex g → ℤ) ∘ Sum.inl, (Pi.single u 1 : symplecticIndex g → ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, lattice_point_eq_period_mulVec, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * periodMatrix X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ : ∃ C : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, N * (periodMatrix X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * periodMatrix X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (symplecticIndex g) (symplecticIndex g) ℝ} (h : N * (periodMatrix X.Ω * B.map ((↑) : ℝ → ℂ)) =
      N * (periodMatrix X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.eq_of_complex_structure_mul_eq (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (symplecticIndex g) (symplecticIndex g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have hCD : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, map_intCast_mul2, map_ofReal_mul2, map_ofReal_map_intCast, map_ofReal_map_intCast, ← Matrix.mul_assoc (periodMatrix _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have hDC : D * C = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.periodLattice4.eq_of_complex_structure_mul_eq (by
    dsimp only
    rw [scalar, map_intCast_mul2, map_ofReal_mul2, map_ofReal_map_intCast, map_ofReal_map_intCast, ← Matrix.mul_assoc, hD, Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [map_ofReal_mul2, map_ofReal_mul2, map_ofReal_map_intCast, ← Matrix.mul_assoc (periodMatrix _), ← Matrix.mul_assoc, hC,
      F.periodLattice4.1, ← Matrix.mul_assoc (periodMatrix _), hj.1, Matrix.smul_mul, Matrix.mul_smul, hC])
  obtain ⟨T, hT⟩ := exists_polarization_of_period_eq F hC
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero)) le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, hjSpec.alternating, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, mul_assoc]
  · have := hjSpec.positive.conjTranspose_mul_mul_same (int_matrix_mulVec_injective_of_period F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul, mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← intCast_map_symplectic_conj] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, hCD, transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared, neg_neg, mul_one, hDC,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem UniformizationData.exists_normalized_period_of_polarization {E : Matrix (symplecticIndex g) (symplecticIndex g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) : ∃ Ω N T, CellAssignment Ω ∧ N.det ≠ 0 ∧ F.IsPeriodNormalization Ω N T E := by
  obtain ⟨Ω, N, C, hOmega, hN, hP, rfl⟩ := exists_polarized_period_normal_form F.periodLattice4 alt pos
  obtain ⟨T, hT⟩ := exists_polarization_of_period_eq F hP
  exact ⟨Ω, N, T, hOmega, hN, hT⟩

end PeriodLatticeRealization
