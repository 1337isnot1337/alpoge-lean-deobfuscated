/- Reading edition
Proves invertibility and compatibility with integer casts for binomial matrices, then
bounds entries and absolute row sums for integer parameters from one through three.
-/

module

public import P.Zeta.J.JoinedDigitBinomialTransform

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.BinomialDigitTransfer.BinomialMatrixBounds

theorem binomial_matrix_isUnit {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (ProjectiveLineShells.pascalShiftMatrix r s) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
  · simp [ProjectiveLineShells.pascalShiftMatrix]
  · intro i l hli
    simp [ProjectiveLineShells.pascalShiftMatrix, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

theorem binomial_matrix_map_intCast {R : Type*} [CommRing R] (r : ℕ) (v : ℤ) :
    (ProjectiveLineShells.pascalShiftMatrix r v).map (Int.cast : ℤ → R) = ProjectiveLineShells.pascalShiftMatrix r (v : R) := by
  ext i l
  simp [ProjectiveLineShells.pascalShiftMatrix]

theorem binomial_transform_bijective {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (ProjectiveLineShells.binomialMatrix (r := r) s) := by
  have hs : Function.Surjective (ProjectiveLineShells.pascalShiftMatrix r s).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (binomial_matrix_isUnit r s)
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem abs_binomial_matrix_entry_le_four_pow (r : ℕ) {v : ℤ} (hWitness : 1 ≤ v ∧ v ≤ 3) (i l : Fin (r + 1)) :
    |ProjectiveLineShells.pascalShiftMatrix r v i l| ≤ 4 ^ r := by
  simp only [ProjectiveLineShells.pascalShiftMatrix]
  rw [abs_mul, abs_pow, Nat.abs_cast, abs_of_pos (by omega : (0 : ℤ) < v)]
  have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.1 l.2
  by_cases hIL : (i : ℕ) ≤ l
  · have hsum : (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) ≤ 4 ^ (l : ℕ) := by
      have h := add_pow (1 : ℤ) 3 (l : ℕ)
      norm_num at h
      rw [h]
      have := Finset.single_le_sum (f := fun m => 3 ^ ((l : ℕ) - m) * (((l : ℕ).choose m : ℕ) : ℤ))
        (s := Finset.range ((l : ℕ) + 1)) (fun m _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hIL))
      simpa [mul_comm] using this
    calc (((l : ℕ).choose i : ℕ) : ℤ) * v ^ ((l : ℕ) - i) ≤ (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) := by
          gcongr
          all_goals omega
      _ ≤ 4 ^ (l : ℕ) := hsum
      _ ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) hl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem sum_abs_binomial_row_le (r : ℕ) {v : ℤ} (hWitness : 1 ≤ v ∧ v ≤ 3) (i : Fin (r + 1)) :
    ∑ l, ((|ProjectiveLineShells.pascalShiftMatrix r v i l| : ℤ) : ℝ) ≤ (r + 1) * 4 ^ r := by
  calc ∑ l, ((|ProjectiveLineShells.pascalShiftMatrix r v i l| : ℤ) : ℝ) ≤ ∑ _l : Fin (r + 1), (4 : ℝ) ^ r :=
        Finset.sum_le_sum fun l _ => by exact_mod_cast abs_binomial_matrix_entry_le_four_pow r hWitness i l
    _ = (r + 1) * 4 ^ r := by simp

end ZetaTheory.GridApproximation.BinomialDigitTransfer.BinomialMatrixBounds
