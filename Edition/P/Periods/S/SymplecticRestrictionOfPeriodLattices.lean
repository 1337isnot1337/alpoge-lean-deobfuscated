/- Reading edition
Restricts a complex period realization along a scaled integral idempotent and obtains a
symplectic factorization with a left inverse and an integrality criterion.
-/

import P.Periods.S.SymplecticPeriodNormalForm

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix

variable {κ ρ : Type} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] {g h : ℕ}

theorem factor_scaled_idempotent {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {e : Matrix κ κ R}
    {d : R} (he : e * e = d • e) : ∃ (r : ℕ) (A : Matrix (Fin r) κ R) (B : Matrix κ (Fin r) R),
      B * A = e ∧ A * B = d • 1 ∧ ∀ m, e *ᵥ m = d • m → ∃ x, B *ᵥ x = m := by
  let S := LinearMap.eqLocus e.mulVecLin (d • LinearMap.id)
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun R κ) S
  have mem (x) : e.mulVecLin x ∈ S := show e *ᵥ e *ᵥ x = d • e *ᵥ x by
    rw [mulVec_mulVec, he, smul_mulVec]
  let a : (κ → R) →ₗ[R] (Fin r → R) := b.equivFun.toLinearMap ∘ₗ e.mulVecLin.codRestrict S mem
  let c : (Fin r → R) →ₗ[R] (κ → R) := S.subtype ∘ₗ b.equivFun.symm.toLinearMap
  refine ⟨r, LinearMap.toMatrix' a, LinearMap.toMatrix' c, ext_iff_mulVec.2 fun x => ?_,
    ext_iff_mulVec.2 fun x => ?_,
    fun m hm => ⟨b.equivFun ⟨m, hm⟩, ?_⟩⟩
  · rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)
  · rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, smul_mulVec,
      one_mulVec]
    have : e.mulVecLin.codRestrict S mem (c x) = d • b.equivFun.symm x :=
      Subtype.ext (b.equivFun.symm x).2
    exact (congrArg b.equivFun this).trans (by rw [map_smul, LinearEquiv.apply_symm_apply])
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)

omit [DecidableEq κ] in
private theorem IsComplexStructure.card_eq_dim_add_dim {P : Matrix (Fin g) κ ℂ} {j} (p : IsComplexStructure P j) :
    Fintype.card κ = g + g := by
  simpa [Module.finrank_pi_fintype, mul_two] using (LinearEquiv.ofBijective
    (P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft κ) p.2).finrank_eq

omit [DecidableEq κ] in
theorem IsComplexStructure.restrict2 {P : Matrix (Fin g) κ ℂ} {j} (p : IsComplexStructure P j) {A : Matrix ρ κ ℝ}
    {B : Matrix κ ρ ℝ}
    {M : Matrix (Fin g) (Fin h) ℂ} {Q : Matrix (Fin h) (Fin g) ℂ} (AB : A * B = 1) (specialize2 : Q * M = 1)
    (he : P * B.map Complex.ofReal * A.map Complex.ofReal = M * (Q * P)) :
    IsComplexStructure (Q * P * B.map Complex.ofReal) (A * j * B) ∧ B * (A * j * B) = j * B ∧
      M * (Q * P * B.map Complex.ofReal) = P * B.map Complex.ofReal := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℝ) (x : β → ℝ) :
      X.map ((↑) : ℝ → ℂ) *ᵥ (fun i => (x i : ℂ)) = fun i => ((X *ᵥ x) i : ℂ) := by
    ext; simp [mulVec, dotProduct]
  have image : M * (Q * P * B.map Complex.ofReal) = P * B.map Complex.ofReal := by
    rw [← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← ofReal_map_matrix_mul, AB, Matrix.map_one _ rfl rfl,
      Matrix.mul_one]
  have keep : B * (A * j * B) = j * B := p.field_point_ext_of_base_change (by
    rw [ofReal_map_matrix_mul, ofReal_map_matrix_mul, ofReal_map_matrix_mul, ofReal_map_matrix_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc P, he, p.1, Matrix.mul_assoc M, Matrix.mul_assoc Q,
        p.1, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, image])
  refine ⟨⟨?_, fun x y hxy => ?_, fun z => ?_⟩, keep, image⟩
  · rw [Matrix.mul_assoc, ← ofReal_map_matrix_mul, keep, ofReal_map_matrix_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc Q, p.1,
      Matrix.mul_smul, Matrix.smul_mul]
  · have := congrArg (M *ᵥ ·) hxy
    simp only [mulVec_mulVec, image] at this
    simp only [← mulVec_mulVec, cast] at this
    simpa [AB] using congrArg (A *ᵥ ·) (p.2.1 this)
  · obtain ⟨y, hy⟩ := p.2.2 (M *ᵥ z)
    refine ⟨A *ᵥ y, ?_⟩
    beta_reduce at hy ⊢
    rw [← cast, mulVec_mulVec, Matrix.mul_assoc Q, Matrix.mul_assoc Q, he, ← Matrix.mul_assoc, specialize2,
      Matrix.one_mul,
      ← mulVec_mulVec, hy, mulVec_mulVec, specialize2, one_mulVec]

theorem exists_symplectic_period_factor {K : Type} [Field K] [CharZero K] (i : K →+* ℂ)
    {Ω N : Matrix (Fin g) (Fin g) ℂ}
    (hOmegaPos : IsPeriodMatrix Ω) {d : ℤ} (d₀ : d ≠ 0) {e : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
      (he : e * e = d • e)
    (hN : periodMatrix Ω * e.map ((↑) : ℤ → ℂ) = (d : ℂ) • (N * periodMatrix Ω)) :
    ∃ h ≤ g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ)
      (Φ : Matrix (Fin g ⊕ Fin g) (Fin h ⊕ Fin h) K) (Ψ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) K),
        IsPeriodMatrix W ∧
      periodMatrix Ω * Φ.map i = M * periodMatrix W ∧ Φᵀ * -J (Fin g) K * Φ = -J (Fin h) K ∧
      (d : K) • (Φ * Ψ) = e.map (↑) ∧ Ψ * Φ = 1 ∧
      ∀ x (m : _ → ℤ), Φ *ᵥ x = (↑) ∘ m → ∃ m' : _ → ℤ, x = (↑) ∘ m' := by
  have scale (R : Type) [CommRing R] {α β : Type} (X : Matrix α β ℤ) :
      (d • X).map ((↑) : ℤ → R) = (d : R) • X.map (↑) := by
    ext; simp
  have hMapNegJ (n : ℕ) : (-J (Fin n) ℤ).map ((↑) : ℤ → K) = -J (Fin n) K := by
    rw [← map_J _ (Int.castRingHom K)]; ext; simp
  have hBSize : (d : ℂ) ≠ 0 := Int.cast_ne_zero.2 d₀
  have minScale : (d : ℝ) ≠ 0 := Int.cast_ne_zero.2 d₀
  have hDerivXi : (d : K) ≠ 0 := Int.cast_ne_zero.2 d₀
  have idem : N * N = (1 : ℂ) • N := by
    have := congrArg (· * e.map ((↑) : ℤ → ℂ)) hN
    beta_reduce at this
    rw [Matrix.mul_assoc, ← map_mul_zmod_SL2, he, scale, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, hN,
      Matrix.mul_smul] at this
    simpa using (congrArg toCols₂ (smul_right_injective _ hBSize (smul_right_injective _ hBSize this))).symm
  obtain ⟨h, Q, M, FieldDegreeStatement, specialize2, -⟩ := factor_scaled_idempotent idem
  obtain ⟨r, A, B, mem_top_of_mem_bot, AB, jet_block_map_eq_top⟩ := factor_scaled_idempotent he
  obtain ⟨j, p, principal⟩ := exists_polarized_complex_structure hOmegaPos
  have hLeftInverse : ((d : ℝ)⁻¹ • A.map ((↑) : ℤ → ℝ)) * B.map ((↑) : ℤ → ℝ) = 1 := by
    rw [Matrix.smul_mul, ← map_mul_zmod_SL2, AB, scale, inv_smul_smul₀ minScale,
      Matrix.map_one _ Int.cast_zero Int.cast_one]
  obtain ⟨p', keep, image⟩ :=
    p.restrict2 hLeftInverse (specialize2.trans (one_smul _ _)) (smul_right_injective _ hBSize (by
    beta_reduce
    rw [← Matrix.mul_assoc, FieldDegreeStatement, ← hN, ← mem_top_of_mem_bot, map_mul_zmod_SL2, ofReal_map_intCast_matrix, ← Matrix.mul_assoc,
      ← Matrix.mul_smul]
    congr 1
    ext
    simp [hBSize]))
  have pos : ((((d : ℝ)⁻¹ • A.map ((↑) : ℤ → ℝ)) * j * B.map ((↑) : ℤ → ℝ))ᵀ *
      (Bᵀ * -J (Fin g) ℤ * B).map ((↑) : ℤ → ℝ)).PosDef := by
    have := principal.positive.conjTranspose_mul_mul_same (B := B.map ((↑) : ℤ →
      ℝ)) fun x y hxy => by
      simpa only [mulVec_mulVec, hLeftInverse, one_mulVec] using congrArg (((d : ℝ)⁻¹ • A.map ((↑) : ℤ →
        ℝ)) *ᵥ ·) hxy
    rwa [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← keep,
      transpose_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map, ← map_mul_zmod_SL2, ← map_mul_zmod_SL2,
      ← Matrix.mul_assoc Bᵀ] at this
  obtain ⟨W, T, C, hW, -, hP, hC⟩ := exists_polarized_period_normal_form p' (by
    rw [transpose_mul, transpose_mul, transpose_transpose, principal.alternating, Matrix.neg_mul,
      Matrix.mul_neg,
      Matrix.mul_assoc]) pos
  have det : IsUnit ((Bᵀ * -J (Fin g) ℤ * B).map ((↑) : ℤ → K)).det := by
    have := pos.det_pos.ne'
    rw [det_mul, mul_ne_zero_iff, ← Int.cast_det, Int.cast_ne_zero] at this
    rw [← Int.cast_det]
    exact (Int.cast_ne_zero.2 this.2).isUnit
  obtain ⟨D, coeffBound2⟩ : ∃ D : Matrix (Fin r) _ K, D * C.map ((↑) : ℤ → K) = 1 :=
    ⟨((Bᵀ * -J (Fin g) ℤ * B).map ((↑) : ℤ → K))⁻¹ * (Cᵀ * -J (Fin h) ℤ).map ((↑) : ℤ → K), by
    rw [Matrix.mul_assoc, ← map_mul_zmod_SL2, hC, nonsing_inv_mul _ det]⟩
  have IsCurveDerivation : C.map ((↑) : ℤ → K) * D = 1 :=
    (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simpa using p'.card_eq_dim_add_dim))).1 coeffBound2
  have back : C.map ((↑) : ℤ → K) * ((d : K)⁻¹ • A.map ((↑) : ℤ → K)) * B.map ((↑) : ℤ →
    K) = C.map (↑) := by
    rw [Matrix.mul_assoc, Matrix.smul_mul, ← map_mul_zmod_SL2, AB, scale, inv_smul_smul₀ hDerivXi,
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
  have inv : C.map ((↑) : ℤ → K) * ((d : K)⁻¹ • A.map ((↑) : ℤ → K)) * (B.map ((↑) : ℤ →
    K) * D) = 1 := by
    rw [← Matrix.mul_assoc, back, IsCurveDerivation]
  refine ⟨h, ?_, W, M * T, _, _, hW, ?_, ?_, ?_, inv, fun x m hm => ?_⟩
  · simpa [specialize2] using (rank_mul_le_left Q M).trans (rank_le_card_width Q)
  · have cast {α : Type} (X : Matrix α (Fin r) ℤ) :
        (X.map ((↑) : ℤ → K) * D).map i = X.map ((↑) : ℤ → ℂ) * D.map i := by
      ext; simp [mul_apply]
    rw [ofReal_map_intCast_matrix] at image hP
    rw [cast, ← Matrix.mul_assoc, ← image, ← hP, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, ← cast, IsCurveDerivation,
      Matrix.map_one _ i.map_zero i.map_one, Matrix.mul_one, Matrix.mul_assoc]
  · have := congrArg (Dᵀ * ·.map ((↑) : ℤ → K) * D) hC
    simp only [map_mul_zmod_SL2, hMapNegJ, transpose_map, Matrix.mul_assoc, IsCurveDerivation] at this
    rw [← Matrix.mul_assoc, ← transpose_mul, IsCurveDerivation, transpose_one, Matrix.one_mul,
      Matrix.mul_one] at this
    simp only [this, transpose_mul, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, coeffBound2, Matrix.one_mul, Matrix.mul_smul,
      smul_inv_smul₀ hDerivXi,
      ← map_mul_zmod_SL2, mem_top_of_mem_bot]
  · obtain ⟨y, rfl⟩ := jet_block_map_eq_top m ((Int.cast_injective (α := K)).comp_left (by
      beta_reduce
      rw [← intCast_matrix_mulVec, show ((↑) : ℤ → K) ∘ (d • m) = (d : K) • ((↑) ∘ m) by
        ext; simp, ← hm,
        mulVec_mulVec, ← Matrix.mul_assoc, ← map_mul_zmod_SL2, ← mem_top_of_mem_bot, Matrix.mul_assoc B, AB,
          Matrix.mul_smul,
        Matrix.mul_one, scale, Matrix.smul_mul, smul_mulVec]))
    refine ⟨C *ᵥ y, ?_⟩
    rw [← one_mulVec x, ← inv, ← mulVec_mulVec, hm, ← intCast_matrix_mulVec, mulVec_mulVec,
      back,
      intCast_matrix_mulVec]

end PeriodLatticeRealization
