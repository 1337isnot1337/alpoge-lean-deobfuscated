/- Reading edition
Flattens matrices into column vectors to realize an integral order as integral block
matrices, then conjugates within the rational symplectic group so a level-type subring
corresponds to integral matrices.
-/

import P.PureShimura.K.KroneckerAmplificationOfSiegelData
import P.PureShimura.I.IntegralRationalMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex Siegel2 Siegel2.GaloisActionOnDomainPoints
open scoped Kronecker
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def matrixToColumn {R : Type} (Y : Matrix ι ι R) : Matrix (ι × ι) Unit R := Matrix.of fun p _ => Y p.1 p.2
theorem kronecker_one_mul_flatten {R : Type} [CommRing R] (X Y : Matrix ι ι R) : (X ⊗ₖ (1 : Matrix ι ι R)) * matrixToColumn Y = matrixToColumn (X * Y) := by
  ext ⟨i, j⟩ u; simp [matrixToColumn, mul_apply, Fintype.sum_prod_type, one_apply]
omit [DecidableEq ι] in
theorem trace_flatten_transpose_mul (X Y : Matrix ι ι ℚ) : ((matrixToColumn Xᵀ)ᵀ * matrixToColumn Y).trace = (X * Y).trace := by
  simp only [trace, diag, matrixToColumn, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Fintype.sum_unique]
theorem selectByKeyOrder (O : Subring (Matrix ι ι ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ (n : ℕ) (B : Matrix (ι × ι) (Fin n) ℚ) (B' : Matrix (Fin n) (ι × ι) ℚ), Wi2 B ∧ B * B' = 1 ∧ B' * B = 1 ∧
      (∀ w ∈ O, Wi2 (B' * (height_mul2 w ⊗ₖ (1 : Matrix ι ι ℚ)) * B)) ∧
      (∀ z : Matrix (Fin n) Unit ℚ, Wi2 z → ∃ w ∈ O, B * z = matrixToColumn (height_mul2 w)) ∧ Wi2 (B' * matrixToColumn 1) := by
  let cur : (ι × ι → ℤ) →ₗ[ℤ] Matrix ι ι ℤ :=
    { toFun x := Matrix.of fun i j => x (i, j), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  obtain ⟨n, B, C, a, b, m⟩ := localShiftPoint ((AddSubgroup.toIntSubmodule O.toAddSubgroup).comap cur) N fun x => h (cur x)
  replace m : ∀ x, cur x ∈ O ↔ ∃ y, B *ᵥ y = x := m
  have hCastNNeZero : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have b' : ((N : ℚ)⁻¹ • height_mul2 C) * height_mul2 B = 1 := by
    rw [Matrix.smul_mul, ← cast_int_mul, b, cast_int_nsmul, cast_int_one, inv_smul_smul₀ hCastNNeZero]
  have key : ∀ (μ : Type) (X : Matrix (ι × ι) μ ℤ), (∀ j, cur (fun p => X p j) ∈ O) → Wi2 (((N : ℚ)⁻¹ • height_mul2 C) * height_mul2 X) :=
    fun μ X hX => by
      choose y hy using fun j => (m _).1 (hX j)
      have : X = B * (Matrix.of y)ᵀ := by ext p j; exact (congrFun (hy j) p).symm
      rw [this, cast_int_mul, ← Matrix.mul_assoc, b', Matrix.one_mul]; exact is_integral_cast_int _
  refine ⟨n, height_mul2 B, (N : ℚ)⁻¹ • height_mul2 C, is_integral_cast_int _, ?_, b', fun w hw => ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_smul, ← cast_int_mul, a, cast_int_nsmul, cast_int_one, inv_smul_smul₀ hCastNNeZero]
  · have : height_mul2 w ⊗ₖ (1 : Matrix ι ι ℚ) = height_mul2 (w ⊗ₖ (1 : Matrix ι ι ℤ)) := by ext p q; simp [height_mul2, one_apply]
    rw [this, Matrix.mul_assoc, ← cast_int_mul]
    refine key _ _ fun j => ?_
    have e : cur (fun p => ((w ⊗ₖ (1 : Matrix ι ι ℤ)) * B) p j) = w * cur fun         p => B p j := by
      ext r s; exact congrFun (congrFun (kronecker_one_mul_flatten w (cur fun p => B p j)) (r, s))      ()
    rw [e]
    exact O.mul_mem hw ((m _).2 ⟨Pi.single j 1, by ext p; simp⟩)
  · obtain ⟨z, rfl⟩ := hz.ex
    exact ⟨_, (m _).2 ⟨fun i => z i (), rfl⟩, by rw [← cast_int_mul]; rfl⟩
  · rw [← cast_int_one]; exact key Unit (matrixToColumn 1) fun _ => O.one_mem

theorem exists_symplectic_conj_of_basis_change {G : ℕ} (f : SymplecticIndex G ≃ ι) {Q : Matrix ι (SymplecticIndex G) ℚ} {Q' : Matrix (SymplecticIndex G) ι ℚ} (h2 : Q' * Q = 1) {Ω : Matrix ι ι ℚ}
    (hPos22 : Ω.submatrix f f = J (Fin G) ℚ) (h : Qᵀ * Ω * Q = J (Fin G) ℚ) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, ∀ X : Matrix ι ι ℚ, α * X.submatrix f f * α⁻¹ = Q' * X * Q := by
  have a : Q'.submatrix id f * Q.submatrix f id = 1 := by rw [submatrix_mul_equiv, h2]; rfl
  have b : (Q.submatrix f id)ᵀ * J (Fin G) ℚ * Q.submatrix f id = J (Fin G) ℚ := by
    nth_rw 1 [← hPos22]
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, h]; rfl
  refine ⟨Q'.submatrix id f, SymplecticGroup.mem_iff'.2 ?_, fun X => ?_⟩
  · nth_rw 1 [← b]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, mul_eq_one_comm.1 a, transpose_one, one_mul, mul_one]
  · rw [inv_eq_right_inv a, submatrix_mul_equiv, submatrix_mul_equiv]; rfl
end
variable {g : ℕ}
abbrev ExtendedSymplecticIndex (g : ℕ) := SymplecticIndex g × EightIndex
abbrev FrameworkConditions (g : ℕ) := Fintype.card (Fin g × ExtendedSymplecticIndex g)
def extendedIndexEquiv (g : ℕ) : Fin (FrameworkConditions g) ≃ Fin g × ExtendedSymplecticIndex g := (Fintype.equivFin _).symm

theorem exists_symplectic_conj_integral_embedding (O : Subring (MatrixFamily g ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ α ∈ symplecticGroup (Fin (FrameworkConditions g)) ℚ,
      (∀ w ∈ O, J (Fin g) ℤ * wᵀ * -J (Fin g) ℤ ∈ O → Wi2 (α * generatorPencil (hIdem4 (extendedIndexEquiv g)) ℚ (intToRat w) * α⁻¹)) ∧
      (∀ Y, Wi2 (α * generatorPencil (hIdem4 (extendedIndexEquiv g)) ℚ Y * α⁻¹) → ∃ w ∈ O, intToRat w = Y) ∧
      ∀ A : MatrixFamily g ℤ, ∃ A' : MatrixFamily (FrameworkConditions g) ℤ, ∀ Y, (intToRat A' * (α * generatorPencil (hIdem4 (extendedIndexEquiv g)) ℚ Y * α⁻¹)).trace = (intToRat A * Y).trace := by
  obtain ⟨n, B, B', z, hNCondition, hBCondition, hBPrimeCondition, hMatrixRelation, hSelected⟩ := selectByKeyOrder O hN h
  have hRightInvMul : ∀ {μ : Type} (X : Matrix (SymplecticIndex g × SymplecticIndex g) μ ℚ), B * (B' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hNCondition, Matrix.one_mul]
  obtain ⟨y₀, hSelected, hBYZeroEq⟩ : ∃ y₀ : Matrix (Fin n) Unit ℚ, Wi2 y₀ ∧ B * y₀ = matrixToColumn (1 : MatrixFamily g ℚ) := ⟨_, hSelected, hRightInvMul _⟩
  have hTransposeInvMul : ∀ {μ : Type} (X : Matrix (SymplecticIndex g × SymplecticIndex g) μ ℚ), B'ᵀ * (Bᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, hNCondition, transpose_one, Matrix.one_mul]
  have km : ∀ {μ : Type} (X Y : MatrixFamily g ℚ) (Z : Matrix (SymplecticIndex g × SymplecticIndex g) μ ℚ), (X ⊗ₖ (1 : MatrixFamily g ℚ)) * ((Y ⊗ₖ (1 : MatrixFamily g ℚ)) * Z) =
      ((X * Y) ⊗ₖ (1 : MatrixFamily g ℚ)) * Z := fun X Y Z => by rw [← Matrix.mul_assoc, ← mul_kronecker_mul, mul_one]
  obtain ⟨G, Q, Q', hGCondition, hQCondition, hQPrimeCondition, hFormRelation, p, i, zp, hProjectionRelation, hInclusionRelation, -⟩ := base_witness_of_siegel_input (Bᵀ * (J (Fin g) ℚ ⊗ₖ (1 : MatrixFamily g ℚ)) * B)
    (B' * ((-J (Fin g) ℚ) ⊗ₖ (1 : MatrixFamily g ℚ)) * B'ᵀ) ((z.translateWitt.mul ((show Wi2 (J (Fin g) ℚ) by rw [← cast_int_symplectic_form]; exact is_integral_cast_int _).tensor2 is_integral_one)).mul z)
    (by
      have : (-J (Fin g) ℚ) ⊗ₖ (1 : MatrixFamily g ℚ) = -(J (Fin g) ℚ ⊗ₖ (1 : MatrixFamily g ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, kronecker_transpose, J_transpose, transpose_one, this, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc])
    (by simp only [Matrix.mul_assoc, hTransposeInvMul, km, neg_mul, J_squared, neg_neg, one_kronecker_one, Matrix.one_mul, hBCondition])
  have r : ∀ (C : Matrix (Fin n) (SymplecticIndex g × SymplecticIndex g) ℚ) (R : Matrix (SymplecticIndex G) (Fin n × EightIndex) ℚ)
      (X : Matrix (SymplecticIndex g × SymplecticIndex g) (SymplecticIndex g × SymplecticIndex g) ℚ),
      R * (C ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * (X ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * ((B ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * Q) =
        R * ((C * X * B) ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * Q := fun C R X => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc R, Matrix.mul_assoc R, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one]
  obtain rfl : G = FrameworkConditions g := by
    have t1 := trace_mul_comm Q Q'
    have t2 := trace_mul_comm B B'
    rw [hGCondition, hQCondition, trace_one, trace_one, Nat.cast_inj] at t1
    rw [hNCondition, hBCondition, trace_one, trace_one, Nat.cast_inj] at t2
    simp only [FrameworkConditions, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at t1 t2 ⊢
    rw [← t2] at t1; nlinarith
  have d : ∀ Y : MatrixFamily g ℚ, ((Y ⊗ₖ (1 : MatrixFamily g ℚ)) ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)).submatrix
      ((hIdem4 (extendedIndexEquiv g)).trans (Equiv.prodAssoc _ _ _).symm) ((hIdem4 (extendedIndexEquiv g)).trans (Equiv.prodAssoc _ _ _).symm) =
        generatorPencil (hIdem4 (extendedIndexEquiv g)) ℚ Y := fun Y => by
    rw [generatorPencil_eq_kronecker_submatrix, ← one_kronecker_one (m := SymplecticIndex g) (n := EightIndex)]; ext a b; exact mul_assoc _ _ _
  obtain ⟨α, a1, a2⟩ := exists_symplectic_conj_of_basis_change ((hIdem4 (extendedIndexEquiv g)).trans (Equiv.prodAssoc _ _ _).symm) (Q := (B ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * Q)
    (Q' := Q' * (B' ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ))) (by
      have := r B' Q' 1
      rwa [one_kronecker_one, Matrix.mul_one, Matrix.mul_one, hBCondition, one_kronecker_one, Matrix.mul_one, hQCondition] at this)
    ((d _).trans (tensor_embed_symplectic_form _ _)) (by rw [transpose_mul, kronecker_transpose, transpose_one, r, hQPrimeCondition])
  have a3 : ∀ Y, α * generatorPencil (hIdem4 (extendedIndexEquiv g)) ℚ Y * α⁻¹ = Q' * ((B' * (Y ⊗ₖ (1 : MatrixFamily g ℚ)) * B) ⊗ₖ (1 : Matrix EightIndex EightIndex ℚ)) * Q :=
    fun Y => by rw [← d, a2, r]
  have hRecoverFlatten : ∀ Y : MatrixFamily g ℚ, B * (p * (α * generatorPencil (hIdem4 (extendedIndexEquiv g)) ℚ Y * α⁻¹) * i * y₀) = matrixToColumn Y := fun Y => by
    rw [a3, hInclusionRelation]; simp only [Matrix.mul_assoc, hRightInvMul, hBYZeroEq, kronecker_one_mul_flatten, mul_one]
  refine ⟨α, a1, fun w hWidthBound periodVector3 => ?_, fun Y y => ?_, fun A => ?_⟩
  · rw [a3]
    refine hFormRelation _ (hBPrimeCondition w hWidthBound) ?_
    have := (hBPrimeCondition _ periodVector3).translateWitt
    rw [cast_int_mul, cast_int_mul, cast_int_neg, cast_int_symplectic_form, show height_mul2 wᵀ = (intToRat w)ᵀ from rfl] at this
    simpa only [transpose_mul, kronecker_transpose, transpose_one, transpose_neg, J_transpose, neg_neg, transpose_transpose,
      Matrix.mul_assoc, hRightInvMul, km] using this
  · obtain ⟨w, hWidthBound, periodVector3⟩ := hMatrixRelation _ (((zp.mul y).mul hProjectionRelation).mul hSelected)
    rw [hRecoverFlatten] at periodVector3
    exact ⟨w, hWidthBound, by ext a b; exact (congrFun (congrFun periodVector3 (a, b)) ()).symm⟩
  · have hFlattenTranspose : Wi2 (matrixToColumn (intToRat A)ᵀ)ᵀ := fun _ _ => is_integral_cast_int A _ _
    obtain ⟨A', e⟩ := ((hProjectionRelation.mul hSelected).mul (hFlattenTranspose.mul (z.mul zp))).ex
    refine ⟨A', fun Y => ?_⟩
    rw [← trace_flatten_transpose_mul (intToRat A), ← hRecoverFlatten Y, show intToRat A' = _ from e, Matrix.mul_assoc (i * _), trace_mul_comm]
    simp only [Matrix.mul_assoc]

end PureShimura2.HasPermutationExpansion
