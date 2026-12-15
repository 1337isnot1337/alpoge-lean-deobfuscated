/- Reading edition
Combines symplectic block identities and theta quasiperiodicity with a spanning hypothesis
to derive a scalar transformation law and uses nonvanishing to show the scalar is nonzero.
-/

module
public import P.AbelianHeights.T.ThetaCharacteristicsAndQuasiperiodicity
public import P.AbelianHeights.S.SymplecticDiagonalParityIdentities
public import P.AbelianHeights.T.ThetaChartsAndFiniteLogNormBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma exp_mul_rearrange_of_add_eq {t x y u v w : ℂ} (h : x + y + w = u + v) :
    exp x * (exp y * t) * exp w = exp u * (t * exp v) := by
  calc exp x * (exp y * t) * exp w = t * exp (x + y + w) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
    _ = exp u * (t * exp v) := by rw [h, Complex.exp_add]; ring

abbrev intMatrixToComplex (A : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  A.map (Int.cast : ℤ → ℂ)

private lemma intVecToComplex_mulVec (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    intVecToComplex2 (A *ᵥ n) = intMatrixToComplex A *ᵥ intVecToComplex2 n := by
  ext j
  simp [intVecToComplex2, mulVec, dotProduct]

private lemma intVecToComplex_neg (n : Fin g → ℤ) : intVecToComplex2 (-n) = -intVecToComplex2 n := by
  ext j
  simp [intVecToComplex2]

private lemma mulVec_dot_eq_dot_transpose_mulVec2 (M : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℂ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ Mᵀ *ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem transformed_theta_int_shift {τ' P : Matrix (Fin g) (Fin g) ℂ}
    {A C : Matrix (Fin g) (Fin g) ℤ} (hτ' : τ'.IsSymm)
    (hP : P = intMatrixToComplex A - τ' * intMatrixToComplex C) (hN : ((intMatrixToComplex C)ᵀ * P).IsSymm)
    (a b α : Fin g → ℂ)
    (ha : ∀ n : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ intVecToComplex2 (A *ᵥ n)) +
        2 * Real.pi * I * (b ⬝ᵥ intVecToComplex2 (C *ᵥ n)) -
        Real.pi * I * (intVecToComplex2 n ⬝ᵥ ((intMatrixToComplex C)ᵀ * intMatrixToComplex A) *ᵥ intVecToComplex2 n)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ intVecToComplex2 n)))
    (n : Fin g → ℤ) (z : Fin g → ℂ) :
    thetaWithComplexCharacteristic τ' a b (P *ᵥ (z + intVecToComplex2 n)) *
        exp (-(Real.pi * I * ((z + intVecToComplex2 n) ⬝ᵥ ((intMatrixToComplex C)ᵀ * P) *ᵥ (z + intVecToComplex2 n)))) =
      exp (2 * Real.pi * I * (α ⬝ᵥ intVecToComplex2 n)) *
        (thetaWithComplexCharacteristic τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((intMatrixToComplex C)ᵀ * P) *ᵥ z)))) := by
  set N := (intMatrixToComplex C)ᵀ * P with hNSpec
  set liftN := intVecToComplex2 n
  have hsplit : P *ᵥ (z + liftN) = P *ᵥ z + τ' *ᵥ intVecToComplex2 (-(C *ᵥ n)) + intVecToComplex2 (A *ᵥ n) := by
    rw [intVecToComplex_neg, intVecToComplex_mulVec, intVecToComplex_mulVec, hP]
    simp only [mulVec_add, sub_mulVec, mulVec_neg, ← mulVec_mulVec]
    abel
  rw [hsplit, theta_translate_int, theta_translate_period hτ', ← ha n]
  have f1 : intVecToComplex2 (-(C *ᵥ n)) ⬝ᵥ τ' *ᵥ intVecToComplex2 (-(C *ᵥ n)) =
      liftN ⬝ᵥ ((intMatrixToComplex C)ᵀ * intMatrixToComplex A) *ᵥ liftN - liftN ⬝ᵥ N *ᵥ liftN := by
    rw [intVecToComplex_neg, intVecToComplex_mulVec, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      mulVec_dot_eq_dot_transpose_mulVec2, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      show τ' * intMatrixToComplex C = intMatrixToComplex A - P by rw [hP]; abel, Matrix.mul_sub, sub_mulVec,
      dotProduct_sub]
  have f2 : intVecToComplex2 (-(C *ᵥ n)) ⬝ᵥ (P *ᵥ z + b) = -(liftN ⬝ᵥ N *ᵥ z) -
      b ⬝ᵥ intVecToComplex2 (C *ᵥ n) := by
    rw [intVecToComplex_neg, neg_dotProduct, dotProduct_add, hNSpec, ← mulVec_mulVec,
      ← mulVec_dot_eq_dot_transpose_mulVec2, dotProduct_comm (intVecToComplex2 (C *ᵥ n)) b, intVecToComplex_mulVec]
    ring
  have hQuadExpand : (z + liftN) ⬝ᵥ N *ᵥ (z + liftN) = z ⬝ᵥ N *ᵥ z + 2 * (liftN ⬝ᵥ N *ᵥ z) + liftN ⬝ᵥ N *ᵥ liftN := by
    have := dot_product_mul_vec_comm_of_is_symm hN z liftN
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  refine exp_mul_rearrange_of_add_eq ?_
  rw [f1, f2, hQuadExpand]
  ring

private theorem transformed_theta_period_shift {τ τ' P : Matrix (Fin g) (Fin g) ℂ}
    {B C D : Matrix (Fin g) (Fin g) ℤ} (hτ : τ.IsSymm) (hτ' : τ'.IsSymm)
    (hP : P * τ = τ' * intMatrixToComplex D - intMatrixToComplex B)
    (hQ : ((intMatrixToComplex D)ᵀ + τ * (intMatrixToComplex C)ᵀ) * P = 1)
    (hN : ((intMatrixToComplex C)ᵀ * P).IsSymm) (a b β : Fin g → ℂ)
    (hb : ∀ m : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ intVecToComplex2 (-(B *ᵥ m))) -
        2 * Real.pi * I * (b ⬝ᵥ intVecToComplex2 (D *ᵥ m)) -
        Real.pi * I * (intVecToComplex2 m ⬝ᵥ ((intMatrixToComplex D)ᵀ * intMatrixToComplex B) *ᵥ intVecToComplex2 m)) =
      exp (-(2 * Real.pi * I * (β ⬝ᵥ intVecToComplex2 m))))
    (m : Fin g → ℤ) (z : Fin g → ℂ) :
    thetaWithComplexCharacteristic τ' a b (P *ᵥ (z + τ *ᵥ intVecToComplex2 m)) *
        exp (-(Real.pi * I * ((z + τ *ᵥ intVecToComplex2 m) ⬝ᵥ ((intMatrixToComplex C)ᵀ * P) *ᵥ
          (z + τ *ᵥ intVecToComplex2 m)))) =
      exp (-(Real.pi * I * (intVecToComplex2 m ⬝ᵥ τ *ᵥ intVecToComplex2 m)) -
          2 * Real.pi * I * (intVecToComplex2 m ⬝ᵥ (z + β))) *
        (thetaWithComplexCharacteristic τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((intMatrixToComplex C)ᵀ * P) *ᵥ z)))) := by
  set N := (intMatrixToComplex C)ᵀ * P with hNSpec
  set mv := intVecToComplex2 m
  have hsplit : P *ᵥ (z + τ *ᵥ mv) =
      P *ᵥ z + τ' *ᵥ intVecToComplex2 (D *ᵥ m) + intVecToComplex2 (-(B *ᵥ m)) := by
    rw [intVecToComplex_neg, intVecToComplex_mulVec, intVecToComplex_mulVec, mulVec_add, mulVec_mulVec, hP,
      sub_mulVec, ← mulVec_mulVec]
    abel
  rw [hsplit, theta_translate_int, theta_translate_period hτ']
  have hb' := hb m
  have hQ' : (intMatrixToComplex D)ᵀ * P + τ * (N) = 1 := by
    rw [hNSpec, ← Matrix.mul_assoc, ← Matrix.add_mul]; exact hQ
  have hQuadForm : intVecToComplex2 (D *ᵥ m) ⬝ᵥ τ' *ᵥ intVecToComplex2 (D *ᵥ m) +
      (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) = mv ⬝ᵥ τ *ᵥ mv + mv ⬝ᵥ ((intMatrixToComplex D)ᵀ * intMatrixToComplex B) *ᵥ mv := by
    rw [intVecToComplex_mulVec, mulVec_dot_eq_dot_transpose_mulVec2, mulVec_dot_eq_dot_transpose_mulVec2, mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, mulVec_mulVec, hτ.eq, ← dotProduct_add, ← add_mulVec]
    have : (intMatrixToComplex D)ᵀ * τ' * intMatrixToComplex D + τ * N * τ =
        τ + (intMatrixToComplex D)ᵀ * intMatrixToComplex B := by
      rw [Matrix.mul_assoc _ τ', show τ' * intMatrixToComplex D = P * τ + intMatrixToComplex B by
        rw [hP]; abel, Matrix.mul_add, ← Matrix.mul_assoc, add_right_comm, ← Matrix.add_mul, hQ',
        Matrix.one_mul]
    rw [this, add_mulVec, dotProduct_add]
  have g2 : intVecToComplex2 (D *ᵥ m) ⬝ᵥ P *ᵥ z + (τ *ᵥ mv) ⬝ᵥ N *ᵥ z = mv ⬝ᵥ z := by
    rw [intVecToComplex_mulVec, mulVec_dot_eq_dot_transpose_mulVec2, mulVec_dot_eq_dot_transpose_mulVec2, mulVec_mulVec, mulVec_mulVec,
      hτ.eq, ← dotProduct_add, ← add_mulVec, hQ', one_mulVec]
  have hQuadExpand : (z + τ *ᵥ mv) ⬝ᵥ N *ᵥ (z + τ *ᵥ mv) =
      z ⬝ᵥ N *ᵥ z + 2 * ((τ *ᵥ mv) ⬝ᵥ N *ᵥ z) + (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) := by
    have := dot_product_mul_vec_comm_of_is_symm hN z (τ *ᵥ mv)
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  have hu : exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ (z + β))) =
      exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ z) +
        (2 * Real.pi * I * (a ⬝ᵥ intVecToComplex2 (-(B *ᵥ m))) -
          2 * Real.pi * I * (b ⬝ᵥ intVecToComplex2 (D *ᵥ m)) -
          Real.pi * I * (mv ⬝ᵥ ((intMatrixToComplex D)ᵀ * intMatrixToComplex B) *ᵥ mv))) := by
    rw [Complex.exp_add _ (_ - _), hb', ← Complex.exp_add]
    congr 1
    rw [dotProduct_add, dotProduct_comm mv β]
    ring
  rw [hu]
  refine exp_mul_rearrange_of_add_eq ?_
  rw [hQuadExpand, dotProduct_add, dotProduct_comm (intVecToComplex2 (D *ᵥ m)) b]
  linear_combination (-(↑Real.pi * I)) * hQuadForm - 2 * ↑Real.pi * I * g2

private lemma symplectic_block_cast_identities {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) :
    (intMatrixToComplex A)ᵀ * intMatrixToComplex C = (intMatrixToComplex C)ᵀ * intMatrixToComplex A ∧
      (intMatrixToComplex B)ᵀ * intMatrixToComplex D = (intMatrixToComplex D)ᵀ * intMatrixToComplex B ∧
      (intMatrixToComplex A)ᵀ * intMatrixToComplex D - (intMatrixToComplex C)ᵀ * intMatrixToComplex B = 1 ∧
      intMatrixToComplex C * (intMatrixToComplex D)ᵀ = intMatrixToComplex D * (intMatrixToComplex C)ᵀ ∧
      (intMatrixToComplex D)ᵀ * intMatrixToComplex A - (intMatrixToComplex B)ᵀ * intMatrixToComplex C = 1 := by
  obtain ⟨h₁, h₂, h₃, -, h₅, -⟩ := symplectic_block_relations5 h
  have h₆ := symplectic_DtA_sub_BtC h
  have hc : ∀ X Y : Matrix (Fin g) (Fin g) ℤ, X = Y → intMatrixToComplex X = intMatrixToComplex Y :=
    fun X Y hXY => by rw [hXY]
  have hmul : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      intMatrixToComplex (X * Y) = intMatrixToComplex X * intMatrixToComplex Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_mul X Y
  have hsub : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      intMatrixToComplex (X - Y) = intMatrixToComplex X - intMatrixToComplex Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_sub X Y
  have hMapOne : intMatrixToComplex (1 : Matrix (Fin g) (Fin g) ℤ) = 1 :=
    (Int.castRingHom ℂ).mapMatrix.map_one
  have hMapTranspose : ∀ X : Matrix (Fin g) (Fin g) ℤ, intMatrixToComplex Xᵀ = (intMatrixToComplex X)ᵀ :=
    fun X => Matrix.transpose_map
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hc _ _ h₁; rwa [hmul, hmul, hMapTranspose, hMapTranspose] at this
  · have := hc _ _ h₂; rwa [hmul, hmul, hMapTranspose, hMapTranspose] at this
  · have := hc _ _ h₃; rwa [hsub, hmul, hmul, hMapTranspose, hMapTranspose, hMapOne] at this
  · have := hc _ _ h₅; rwa [hmul, hmul, hMapTranspose, hMapTranspose] at this
  · have := hc _ _ h₆; rwa [hsub, hmul, hmul, hMapTranspose, hMapTranspose, hMapOne] at this

theorem symplectic_inv_transpose_identities (hact : symplecticActionWellDefined2)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    sourceSiegel (symplecticAction2 γ τ) ∧ IsUnit ((symplecticDenominator γ τ)⁻¹ᵀ).det ∧
      (symplecticDenominator γ τ)⁻¹ᵀ =
        intMatrixToComplex γ.toBlocks₁₁ - symplecticAction2 γ τ * intMatrixToComplex γ.toBlocks₂₁ ∧
      (symplecticDenominator γ τ)⁻¹ᵀ * τ =
        symplecticAction2 γ τ * intMatrixToComplex γ.toBlocks₂₂ - intMatrixToComplex γ.toBlocks₁₂ ∧
      ((intMatrixToComplex γ.toBlocks₂₂)ᵀ + τ * (intMatrixToComplex γ.toBlocks₂₁)ᵀ) *
        (symplecticDenominator γ τ)⁻¹ᵀ = 1 ∧
      ((intMatrixToComplex γ.toBlocks₂₁)ᵀ * (symplecticDenominator γ τ)⁻¹ᵀ).IsSymm := by
  obtain ⟨hActMem, hActProp, -⟩ := hact g γ hγ τ hτ
  obtain ⟨hCA, hBD, hAD, hCD, hDA⟩ :=
    symplectic_block_cast_identities (fromBlocks_toBlocks_mem_symplectic hγ)
  set blockA := intMatrixToComplex γ.toBlocks₁₁
  set blockB := intMatrixToComplex γ.toBlocks₁₂
  set blockC := intMatrixToComplex γ.toBlocks₂₁
  set Dc := intMatrixToComplex γ.toBlocks₂₂
  set Q := symplecticDenominator γ τ with hQDef
  set τ' := symplecticAction2 γ τ with hTauDef
  have hQInv : Q * Q⁻¹ = 1 := mul_nonsing_inv Q hActMem
  have hQQ' : Q⁻¹ * Q = 1 := nonsing_inv_mul Q hActMem
  have hPQ : Q⁻¹ᵀ * Qᵀ = 1 := by rw [← transpose_mul, hQInv, transpose_one]
  have hQP : Qᵀ * Q⁻¹ᵀ = 1 := by rw [← transpose_mul, hQQ', transpose_one]
  have hQTranspose : Qᵀ = Dcᵀ + τ * blockCᵀ := by
    rw [hQDef, symplecticDenominator, transpose_add, transpose_mul, hτ.1.eq, add_comm]
  have huniq : ∀ X Y : Matrix (Fin g) (Fin g) ℂ, Qᵀ * X = Y → X = Q⁻¹ᵀ * Y := by
    intro X Y hXY
    rw [← hXY, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have hTransposeRelation : Qᵀ * τ' = τ * blockAᵀ + blockBᵀ := by
    conv_lhs => rw [← hActProp.1.eq]
    rw [hTauDef, symplecticAction2, transpose_mul, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
      symplecticNumerator, transpose_add, transpose_mul, hτ.1.eq]
  refine ⟨hActProp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_transpose]
    exact (isUnit_nonsing_inv_det Q hActMem)
  · symm
    rw [← Matrix.mul_one (Q⁻¹ᵀ)]
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hTransposeRelation, hQTranspose]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hCA, ← hDA]
    abel
  · symm
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hTransposeRelation, hQTranspose]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hBD, sub_eq_iff_eq_add.mp hAD, Matrix.mul_add, Matrix.mul_one]
    abel
  · rw [← hQTranspose, hQP]
  · have hC : Q * blockCᵀ = blockC * Qᵀ := by
      rw [hQTranspose, hQDef, symplecticDenominator, Matrix.add_mul, Matrix.mul_add, hCD,
        Matrix.mul_assoc]
      abel
    have hsym : blockCᵀ * Q⁻¹ᵀ = Q⁻¹ * blockC := by
      calc blockCᵀ * Q⁻¹ᵀ = Q⁻¹ * (Q * blockCᵀ) * Q⁻¹ᵀ := by
            rw [← Matrix.mul_assoc, hQQ', Matrix.one_mul]
        _ = Q⁻¹ * blockC := by rw [hC, Matrix.mul_assoc, Matrix.mul_assoc, hQP, Matrix.mul_one]
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_transpose, transpose_transpose, hsym]

private lemma half_int_dot_intVecToComplex (u v : Fin g → ℤ) :
    (fun i => (u i : ℂ) / 2) ⬝ᵥ intVecToComplex2 v = ((u ⬝ᵥ v : ℤ) : ℂ) / 2 := by
  simp only [dotProduct, intVecToComplex2, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma intVecToComplex_quadratic_form (S : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    intVecToComplex2 n ⬝ᵥ intMatrixToComplex S *ᵥ intVecToComplex2 n = ((n ⬝ᵥ S *ᵥ n : ℤ) : ℂ) := by
  rw [← intVecToComplex_mulVec]
  simp [dotProduct, intVecToComplex2]

private lemma cast_transpose_mul_cast (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (intMatrixToComplex X)ᵀ * intMatrixToComplex Y = intMatrixToComplex (Xᵀ * Y) := by
  rw [show intMatrixToComplex (Xᵀ * Y) = intMatrixToComplex Xᵀ * intMatrixToComplex Y from
    (Int.castRingHom ℂ).mapMatrix.map_mul _ _]
  rfl

private lemma exp_pi_I_mul_even_int (j : ℤ) : exp (Real.pi * I * (2 * j)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨j, by ring⟩

private lemma symplectic_int_shift_phase_trivial {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (n : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ intVecToComplex2 (γ.toBlocks₁₁ *ᵥ n)) +
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ intVecToComplex2 (γ.toBlocks₂₁ *ᵥ n)) -
        Real.pi * I * (intVecToComplex2 n ⬝ᵥ ((intMatrixToComplex γ.toBlocks₂₁)ᵀ *
          intMatrixToComplex γ.toBlocks₁₁) *ᵥ intVecToComplex2 n)) =
      exp (2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ intVecToComplex2 n)) := by
  have hb := fromBlocks_toBlocks_mem_symplectic hγ
  obtain ⟨hCA, -, -, -, -, -⟩ := symplectic_block_relations5 hb
  obtain ⟨k, hk⟩ := diag_parity_first_columns hb
  have hS : (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hCA]
  obtain ⟨k', hk'⟩ := int_quad_form_eq_diag_dot_add_two_mul hS n
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₁₁ *ᵥ n) +
      (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₂₁ *ᵥ n) -
      n ⬝ᵥ (γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁) *ᵥ n = 2 * j := by
    refine ⟨k ⬝ᵥ n - k', ?_⟩
    rw [← hCA, hk', dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose, ← add_dotProduct, hk, add_dotProduct, smul_dotProduct]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [zero_dotProduct, mul_zero, Complex.exp_zero, half_int_dot_intVecToComplex,
    half_int_dot_intVecToComplex, cast_transpose_mul_cast,
    intVecToComplex_quadratic_form]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← exp_pi_I_mul_even_int j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

private lemma symplectic_period_shift_phase_trivial {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (m : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          intVecToComplex2 (-(γ.toBlocks₁₂ *ᵥ m))) -
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          intVecToComplex2 (γ.toBlocks₂₂ *ᵥ m)) -
        Real.pi * I * (intVecToComplex2 m ⬝ᵥ ((intMatrixToComplex γ.toBlocks₂₂)ᵀ *
          intMatrixToComplex γ.toBlocks₁₂) *ᵥ intVecToComplex2 m)) =
      exp (-(2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ intVecToComplex2 m))) := by
  have hb := fromBlocks_toBlocks_mem_symplectic hγ
  obtain ⟨-, hBD, -, -, -, -⟩ := symplectic_block_relations5 hb
  obtain ⟨k, hk⟩ := diag_parity_second_columns hb
  have hS : (γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hBD]
  obtain ⟨k', hk'⟩ := int_quad_form_eq_diag_dot_add_two_mul hS m
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ
      (-(γ.toBlocks₁₂ *ᵥ m)) - (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ
      (γ.toBlocks₂₂ *ᵥ m) - m ⬝ᵥ (γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂) *ᵥ m = 2 * j := by
    refine ⟨-(k ⬝ᵥ m + k'), ?_⟩
    have hkDot := congrArg (· ⬝ᵥ m) hk
    simp only [add_dotProduct, smul_dotProduct] at hkDot
    rw [← hBD, hk', dotProduct_neg, dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose]
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hkDot
    linear_combination (-1 : ℤ) * hkDot
  rw [zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, half_int_dot_intVecToComplex,
    half_int_dot_intVecToComplex, cast_transpose_mul_cast,
    intVecToComplex_quadratic_form]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← exp_pi_I_mul_even_int j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

theorem exists_symplectic_theta_scalar (hact : symplecticActionWellDefined2) (hTheta21 : thetaFunctionsSpannedByBasis2)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    ∃ s : ℂ, ∀ z : Fin g → ℂ,
      thetaWithComplexCharacteristic (symplecticAction2 γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((intMatrixToComplex γ.toBlocks₂₁)ᵀ *
          (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * thetaWithComplexCharacteristic τ 0 0 z := by
  obtain ⟨hActProp, -, hP₁, hP₂, hQ, hN⟩ := symplectic_inv_transpose_identities hact hγ hτ
  refine exists_scalar_mul_theta_of_periods hTheta21 hτ 0 0 ?_
    (fun n z => transformed_theta_int_shift hActProp.1 hP₁ hN _ _ 0
      (symplectic_int_shift_phase_trivial hγ) n z)
    (fun m z => transformed_theta_period_shift hτ.1 hActProp.1 hP₂ hQ hN _ _ 0
      (symplectic_period_shift_phase_trivial hγ) m z)
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2]
  have hq : Differentiable ℂ fun z : Fin g → ℂ => z ⬝ᵥ ((intMatrixToComplex γ.toBlocks₂₁)ᵀ *
      (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z := by
    unfold dotProduct mulVec dotProduct; fun_prop
  exact (differentiable_theta_rational_mulVec 2 two_pos hActProp _ _ _).mul
    ((hq.const_mul _).neg.cexp)

theorem exists_nonzero_symplectic_theta_scalar (hact : symplecticActionWellDefined2)
    (hTheta21 : thetaFunctionsSpannedByBasis2) (hnz : thetaFunctionNonvanishing)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ z : Fin g → ℂ,
      thetaWithComplexCharacteristic (symplecticAction2 γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((intMatrixToComplex γ.toBlocks₂₁)ᵀ *
          (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * thetaWithComplexCharacteristic τ 0 0 z := by
  obtain ⟨s, hs⟩ := exists_symplectic_theta_scalar hact hTheta21 hγ hτ
  refine ⟨s, fun h0 => ?_, hs⟩
  obtain ⟨hActProp, hActAux, -⟩ := symplectic_inv_transpose_identities hact hγ hτ
  set P := (symplecticDenominator γ τ)⁻¹ᵀ
  obtain ⟨z₀, hz₀⟩ := hnz g 2 _ hActProp
    (residueVector3 2 two_pos fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i,
      residueVector3 2 two_pos fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i)
  have hPz : P *ᵥ (P⁻¹ *ᵥ z₀) = z₀ := by
    rw [mulVec_mulVec, mul_nonsing_inv P ((P.isUnit_iff_isUnit_det).1
      ((P.isUnit_iff_isUnit_det).2 hActAux)), one_mulVec]
  have h := hs (P⁻¹ *ᵥ z₀)
  rw [h0, zero_mul, hPz] at h
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2, theta_rational_eq_phase_mul_series 2 two_pos] at h
  simp only [mul_eq_zero, Complex.exp_ne_zero, false_or, or_false] at h
  exact hz₀ h

end ArithmeticCore.AbelianHeights2
