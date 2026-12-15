/- Reading edition
Applies the homogeneous radical bound to products of terms a + tb with coprime a and b and
indices drawn from a bounded range.
-/

module
public import P.Consequences.U.UniformPolynomialRadicalPredicates
public import P.Consequences.S.ShiftedProductCoefficientBound

@[expose] public section

namespace ArithmeticResults

open StatementData Polynomial

theorem progression_product_radical_bound {K : ℕ → ℕ → ℕ → ℕ} (hK : HomogeneousRadicalBound K) (W n : ℕ)
    {s : Finset ℕ} (hs : s ⊆ Finset.range W) {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) :
    max (a : ℝ) (b : ℝ) ^ ((s.card : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
      (K s.card (W ^ s.card) n : ℝ) * (abcRadical (∏ t ∈ s, (a + t * b)) : ℝ) := by
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hcast : (∏ t ∈ s, ((a : ℤ) + (t : ℤ) * (b : ℤ))) = ((∏ t ∈ s, (a + t * b) : ℕ) : ℤ) := by
    push_cast; rfl
  have hpos : 0 < ∏ t ∈ s, (a + t * b) :=
    Finset.prod_pos fun t _ => lt_of_lt_of_le ha (Nat.le_add_right _ _)
  have hProdHomogNe : homogenizedEval2 (∏ t ∈ s, (X + C (t : ℤ))) a b ≠ 0 := by
    rw [homogenization_prod_X_add_C, hcast]
    exact_mod_cast hpos.ne'
  have h := hK _ (separable_map_prod_X_add_C s) (W ^ s.card) n (abs_coeff_prod_X_add_le_pow hs) a b hcop hProdHomogNe
  rw [nat_degree_prod_X_add_C, homogenization_prod_X_add_C, hcast, Int.natAbs_natCast] at h
  simpa using h

end ArithmeticResults
