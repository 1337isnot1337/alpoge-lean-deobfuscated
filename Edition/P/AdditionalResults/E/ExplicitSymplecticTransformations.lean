/- Reading edition
Constructs integral symplectic matrices realizing first-coordinate translations,
unimodular congruences, and partial inversion, and computes the determinant of the partial
inversion denominator.
-/

module

public import P.AdditionalResults.S.SiegelReductionAndSymplecticActions

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PolynomialHeightBounds.levelReduction2

open Matrix

theorem int_cast_complex_matrix_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem int_cast_complex_matrix_zero {n : Type*} :
    (0 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 0 :=
  Matrix.map_zero _ Int.cast_zero

theorem int_cast_complex_matrix_sub {n : Type*} (M N : Matrix n n ℤ) :
    (M - N).map ((↑) : ℤ → ℂ) = M.map (↑) - N.map (↑) :=
  Matrix.map_sub _ Int.cast_sub M N

theorem int_cast_complex_matrix_neg {n : Type*} (M : Matrix n n ℤ) :
    (-M).map ((↑) : ℤ → ℂ) = -M.map (↑) :=
  Matrix.map_neg _ Int.cast_neg M

theorem int_cast_complex_matrix_mul {n : Type*} [Fintype n] (M N : Matrix n n ℤ) :
    (M * N).map ((↑) : ℤ → ℂ) = M.map (↑) * N.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

def firstTranslationMatrix (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (single 0 0 k) 0 1

theorem first_translation_mem_symplectic (g : ℕ) (k : ℤ) :
    firstTranslationMatrix g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [firstTranslationMatrix, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  simp [transpose_single]

theorem exists_symplectic_first_translation : TranslationRealized := by
  intro g k
  refine ⟨firstTranslationMatrix g k, first_translation_mem_symplectic g k, fun τ => ?_⟩
  simp only [act2, automorphyFactor7, firstTranslationMatrix, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, int_cast_complex_matrix_one, int_cast_complex_matrix_zero,
    zero_mul, zero_add, one_mul, inv_one, mul_one]
  congr 1
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [single_apply, h]

def congruenceMatrix {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

theorem congruence_matrix_mem_symplectic {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    congruenceMatrix U ∈ symplecticGroup (Fin g) ℤ := by
  rw [congruenceMatrix, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp [mul_nonsing_inv U hU]

theorem exists_symplectic_congruence : UnimodularActionRealized := by
  intro g U hU
  refine ⟨congruenceMatrix U, congruence_matrix_mem_symplectic U hU, fun τ => ?_⟩
  have hinv : (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
    apply inv_eq_left_inv
    rw [← int_cast_complex_matrix_mul, mul_nonsing_inv U hU, int_cast_complex_matrix_one]
  simp only [act2, automorphyFactor7, congruenceMatrix, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, int_cast_complex_matrix_zero, zero_mul, zero_add, add_zero, hinv,
    transpose_map]

def firstProjector (g : ℕ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ := single 0 0 1

theorem transpose_first_projector (g : ℕ) : (firstProjector g)ᵀ = firstProjector g := by
  simp [firstProjector, transpose_single]

theorem first_projector_mul_self (g : ℕ) : firstProjector g * firstProjector g = firstProjector g := by
  simp [firstProjector]

def partialInversionMatrix2 (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - firstProjector g) (-firstProjector g) (firstProjector g) (1 - firstProjector g)

theorem partial_inversion_mem_symplectic (g : ℕ) : partialInversionMatrix2 g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  have hE := first_projector_mul_self g
  rw [partialInversionMatrix2, SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_sub, transpose_one, transpose_neg, transpose_first_projector]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mul_sub, sub_mul, mul_neg, neg_mul, one_mul, mul_one, hE] <;> abel

def firstRowReplacement {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then τ 0 j else (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j

theorem complex_cast_first_projector (g : ℕ) : (firstProjector g).map ((↑) : ℤ → ℂ) = single 0 0 1 := by
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [firstProjector, single_apply, h]

theorem partial_inversion_denominator {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    automorphyFactor7 (partialInversionMatrix2 g) τ = firstRowReplacement τ := by
  have h1 : (1 - firstProjector g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [int_cast_complex_matrix_sub, int_cast_complex_matrix_one, complex_cast_first_projector]
  rw [automorphyFactor7, partialInversionMatrix2, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, complex_cast_first_projector, h1]
  ext i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp [firstRowReplacement]
    · simp [firstRowReplacement, hj, one_apply_ne' hj, single_apply, Ne.symm hj]
  · simp [firstRowReplacement, hi, single_mul_apply_of_ne (h := hi), single_apply, Ne.symm hi]

theorem det_first_row_replacement {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : (firstRowReplacement τ).det = τ 0 0 := by
  have hU : (firstRowReplacement τ).IsUpperTriangular := by
    intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hij' : i ≠ j := fun h => (lt_irrefl j) (h ▸ hij)
    simp [firstRowReplacement, hi, one_apply_ne hij']
  rw [det_of_isUpperTriangular hU, Fin.prod_univ_succ]
  simp [firstRowReplacement, Fin.succ_ne_zero]

theorem complement_projector_mul_apply {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (i j : Fin (g + 1)) :
    ((1 - single 0 0 1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) * τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j =
      if i = 0 then 0 else τ i j := by
  rw [sub_mul, one_mul, Matrix.sub_apply]
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi, single_mul_apply_of_ne (h := hi)]

theorem partial_inversion_mul_denominator {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (h : τ 0 0 ≠ 0) :
    inversionAction τ * firstRowReplacement τ =
      (1 - firstProjector g).map ((↑) : ℤ → ℂ) * τ + (-firstProjector g).map ((↑) : ℤ → ℂ) := by
  have h1 : (1 - firstProjector g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [int_cast_complex_matrix_sub, int_cast_complex_matrix_one, complex_cast_first_projector]
  have h2 : (-firstProjector g).map ((↑) : ℤ → ℂ) = -single 0 0 1 := by
    rw [int_cast_complex_matrix_neg, complex_cast_first_projector]
  rw [h1, h2]
  ext i j
  rw [Matrix.add_apply, complement_projector_mul_apply, mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [inversionAction, firstRowReplacement, Fin.succ_ne_zero]
    field_simp
  · simp [inversionAction, firstRowReplacement, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm]
    field_simp
    ring
  · simp [inversionAction, firstRowReplacement, Fin.succ_ne_zero, sub_mul, single_apply, (Fin.succ_ne_zero i').symm]
    field_simp
  · simp [inversionAction, firstRowReplacement, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm, (Fin.succ_ne_zero i').symm]
    field_simp
    ring

theorem exists_symplectic_partial_inversion : QuarterTurnSymplectic := by
  intro g
  refine ⟨partialInversionMatrix2 g, partial_inversion_mem_symplectic g, fun τ => ⟨?_, fun h => ?_⟩⟩
  · rw [partial_inversion_denominator, det_first_row_replacement]
  · have hDetUnit : IsUnit (firstRowReplacement τ).det := by
      rw [det_first_row_replacement]
      exact Ne.isUnit h
    rw [act2, partial_inversion_denominator, partialInversionMatrix2, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      ← partial_inversion_mul_denominator τ h]
    exact mul_nonsing_inv_cancel_right _ _ hDetUnit

end PolynomialHeightBounds.levelReduction2
