/- Reading edition
P.M15530 · Why do integer columns keep the diagonal away from zero?

Write uᵢ for column i of U. Entry (i, j) of UᵀYU is uᵢᵀYuⱼ (source lines 60–66), so the
diagonal entries are values of the quadratic form of Y at integer vectors.

A lower bound for the form. Let A be real symmetric. If t ≤ λᵢ for every eigenvalue, then
A − tI is orthogonally similar to the diagonal matrix with entries λᵢ − t. It is positive
semidefinite, which says t|x|² ≤ xᵀAx (lines 20–42). For positive definite Y, lines 44–56
take t = 1/(1 + Σ 1/λᵢ), a positive number below every λᵢ. The summand 1 also covers an
empty index set.

A lower bound for the columns. Since det U = ±1, no column is zero (lines 78–85), and the
diagonal entries are positive (lines 87–90). Since the entries are integers, a nonzero
entry n has 1 ≤ |n| ≤ n², so |uᵢ|² ≥ 1 (lines 92–118).

P.M76377 combines the two bounds: every diagonal entry of UᵀYU is at least min(t, 1), which
does not depend on U. It then minimizes diagProduct U Y, the product of these entries
(line 75).
-/

module

public import P.AdditionalResults.S.SiegelReductionAndSymplecticActions
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PolynomialHeightBounds.levelReduction2

open Matrix Unitary

theorem quadForm_ge_of_eigenvalue_ge {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (t : ℝ) (ht : ∀ i, t ≤ hA.eigenvalues i) (x : n → ℝ) :
    t * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  have hShiftPSD : (A - t • (1 : Matrix n n ℝ)).PosSemidef := by
    have e : A - t • (1 : Matrix n n ℝ) = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (diagonal (fun i => hA.eigenvalues i - t)) := by
      have hd : diagonal (fun i => hA.eigenvalues i - t)
          = diagonal (RCLike.ofReal ∘ hA.eigenvalues) - t • (1 : Matrix n n ℝ) := by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [diagonal_apply_ne _ h, one_apply_ne h]
      rw [hd, map_sub, map_smul, map_one, ← hA.spectral_theorem]
    rw [e]
    simp only [Unitary.conjStarAlgAut_apply, isUnit_coe.posSemidef_star_right_conjugate_iff]
    refine posSemidef_diagonal_iff.mpr ?_
    intro i
    show (0 : ℝ) ≤ hA.eigenvalues i - t
    linarith [ht i]
  have h0 := hShiftPSD.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h0
  linarith

theorem exists_pos_lower_bound {n : Type*} [Fintype n] (f : n → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, t ≤ f i := by
  have hs : 0 ≤ ∑ i, (f i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hf i)).le
  refine ⟨(1 + ∑ i, (f i)⁻¹)⁻¹, inv_pos.2 (by linarith), fun i => ?_⟩
  have hi : (f i)⁻¹ ≤ ∑ j, (f j)⁻¹ :=
    Finset.single_le_sum (f := fun j => (f j)⁻¹) (fun j _ => (inv_pos.2 (hf j)).le) (Finset.mem_univ i)
  rw [inv_le_comm₀ (by linarith) (hf i)]
  linarith

theorem exists_pos_quadForm_lower_bound {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ} (hY : Y.PosDef) :
    ∃ l : ℝ, 0 < l ∧ ∀ x : n → ℝ, l * (x ⬝ᵥ x) ≤ x ⬝ᵥ Y *ᵥ x := by
  obtain ⟨t, ht, hle⟩ := exists_pos_lower_bound _ hY.eigenvalues_pos
  exact ⟨t, ht, quadForm_ge_of_eigenvalue_ge hY.1 t hle⟩

def realColumn {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (i : Fin g) : Fin g → ℝ := fun k => (U k i : ℝ)

theorem congr_apply_eq_dotProduct {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ) (i j : Fin g) :
    congr U Y i j = realColumn U i ⬝ᵥ Y *ᵥ realColumn U j := by
  simp only [congr, mul_apply, transpose_apply, map_apply, realColumn, dotProduct, mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem bilinear_symm_of_hermitian {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.IsHermitian) (u v : Fin g → ℝ) :
    u ⬝ᵥ Y *ᵥ v = v ⬝ᵥ Y *ᵥ u := by
  have hT : Yᵀ = Y := by
    have := hY.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]

def diagProduct {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ) : ℝ :=
  ∏ i, congr U Y i i

theorem column_ne_zero_of_unimodular {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (i : Fin g) :
    realColumn U i ≠ 0 := by
  intro h
  have h0 : U.det = 0 := det_eq_zero_of_column_eq_zero i fun k => by
    have := congrFun h k
    simpa [realColumn] using this
  rw [h0] at hU
  exact not_isUnit_zero hU

theorem congr_diag_pos {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) (i : Fin g) : 0 < congr U Y i i := by
  rw [congr_apply_eq_dotProduct]
  simpa using hY.dotProduct_mulVec_pos (column_ne_zero_of_unimodular hU i)

theorem abs_le_sq2 (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have := Int.one_le_abs h
      rw [← Int.cast_abs]
      exact_mod_cast this
    rw [← sq_abs]
    nlinarith

theorem coord_sq_le_normSq2 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (i k : Fin g) :
    (realColumn U i k) ^ 2 ≤ realColumn U i ⬝ᵥ realColumn U i := by
  rw [dotProduct, sq]
  exact Finset.single_le_sum (f := fun j => realColumn U i j * realColumn U i j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ k)

theorem one_le_column_normSq {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (i : Fin g) :
    1 ≤ realColumn U i ⬝ᵥ realColumn U i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (column_ne_zero_of_unimodular hU i)
  have hk' : U k i ≠ 0 := by
    intro h; apply hk; simp [realColumn, h]
  have h1 : (1 : ℝ) ≤ |(U k i : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk'
  have h2 := coord_sq_le_normSq2 U i k
  have h3 := abs_le_sq2 (U k i)
  simp only [realColumn] at h2
  linarith

end PolynomialHeightBounds.levelReduction2
