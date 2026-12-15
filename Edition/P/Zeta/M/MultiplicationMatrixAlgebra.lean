/- Reading edition
Shows square truncated multiplication matrices of integer polynomials are multiplicative,
depend only on low coefficients, send constants to scalars, and have determinant the
constant coefficient to the b.
-/

module
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.Loc.LocalIndex2.MatrixFamily

open AuxiliaryTheory AuxiliaryTheory.LocalModels Polynomial

theorem mult_matrix_mul (p q : ℤ[X]) (b : ℕ) : multMatrix (p * q) b b = multMatrix p b b * multMatrix q b b := by
  ext r i
  rw [Matrix.mul_apply]
  simp only [multMatrix]
  rw [mul_assoc, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap_prod_mk]
  have hr : (r : ℕ) < b := r.isLt
  let g : ℕ → ℤ := fun k => (p * X ^ k).coeff (r : ℕ) * (q * X ^ (i : ℕ)).coeff k
  have e1 : ∀ k ∈ Finset.range ((r : ℕ).succ),
      p.coeff ((r : ℕ) - k) * (q * X ^ (i : ℕ)).coeff k = g k := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [g]
    rw [coeff_mul_X_pow' p k, if_pos (by omega)]
  rw [Finset.sum_congr rfl e1]
  rw [Finset.sum_subset (s₂ := Finset.range b) ?_ ?_]
  · exact (Fin.sum_univ_eq_sum_range g b).symm
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro j _ hj
    rw [Finset.mem_range] at hj
    rw [coeff_mul_X_pow' p j, if_neg (by omega), zero_mul]

theorem mult_matrix_congr_trunc {p q : ℤ[X]} {b : ℕ} (h : ∀ i < b, p.coeff i = q.coeff i) :
    multMatrix p b b = multMatrix q b b := by
  ext r i
  simp only [multMatrix, coeff_mul_X_pow']
  split_ifs with hi
  · exact h _ (by omega)
  · rfl

theorem mult_matrix_C (c : ℤ) (b : ℕ) : multMatrix (C c) b b = c • (1 : Matrix (Fin b) (Fin b) ℤ) := by
  ext r i
  simp only [multMatrix, coeff_C_mul, coeff_X_pow, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.ext_iff]

theorem mult_matrix_det (p : ℤ[X]) (b : ℕ) : (multMatrix p b b).det = p.coeff 0 ^ b := by
  rw [Matrix.det_of_lowerTriangular]
  · simp only [multMatrix, coeff_mul_X_pow', le_refl, if_true, Nat.sub_self]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro r i hri
    have hlt : (r : ℕ) < i := hri
    simp only [multMatrix, coeff_mul_X_pow']
    rw [if_neg (by omega)]

end ZetaTheory.Probabilistic.Loc.LocalIndex2.MatrixFamily
