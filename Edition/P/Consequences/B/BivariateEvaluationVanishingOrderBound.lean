/- Reading edition
Bounds the vanishing order of a bivariate polynomial with integral coefficients from below
using its individual degree bounds and the negative parts of the input orders.
-/

module
public import P.Consequences.T.TruncatedPrimeSumsAndJHeightStatements

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma max_one_valuation_eq_exp_neg_min {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    max 1 (w.valuation L x) = WithZero.exp (-min 0 (projectiveVanishingOrder w x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [projectiveVanishingOrder]
  · have h0 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    conv_lhs => rw [← WithZero.exp_log h0, ← WithZero.exp_zero]
    rw [projectiveVanishingOrder]
    rcases le_total 0 (WithZero.log (w.valuation L x)) with h | h
    · rw [max_eq_right (WithZero.exp_le_exp.2 h), min_eq_right (neg_nonpos.2 h), neg_neg]
    · rw [max_eq_left (WithZero.exp_le_exp.2 h), min_eq_left (neg_nonneg.2 h), neg_zero]

private lemma valuation_le_one_of_is_integral3 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {y : L} (hy : IsIntegral ℤ y) : w.valuation L y ≤ 1 :=
  w.valuation_le_one (K := L) (⟨y, hy⟩ : 𝓞 L)

theorem bivariate_eval_vanishing_order_lower {R L : Type} [CommRing R] [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (θ : R →+* L) (hθ : ∀ x, IsIntegral ℤ (θ x))
    (P : MvPolynomial (Fin 2) R) (a : ℕ) (h₀ : P.degreeOf 0 ≤ a) (h₁ : P.degreeOf 1 ≤ a)
    (j₁ j₂ : L) :
    (a : ℝ) * (min 0 (projectiveVanishingOrder w j₁ : ℝ) + min 0 (projectiveVanishingOrder w j₂ : ℝ)) ≤
      projectiveVanishingOrder w (MvPolynomial.eval₂ θ ![j₁, j₂] P) := by
  classical
  set B : ℤ := a * (min 0 (projectiveVanishingOrder w j₁) + min 0 (projectiveVanishingOrder w j₂)) with hBDef
  have hB : B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  have hPowBound8 : ∀ (x : L) (n : ℕ), n ≤ a →
      w.valuation L x ^ n ≤ WithZero.exp (-min 0 (projectiveVanishingOrder w x)) ^ a := fun x n hn => by
    rw [← max_one_valuation_eq_exp_neg_min]
    exact (pow_le_pow_left' (le_max_right _ _) n).trans (pow_le_pow_right' (le_max_left _ _) hn)
  have key : w.valuation L (MvPolynomial.eval₂ θ ![j₁, j₂] P) ≤ WithZero.exp (-B) := by
    rw [MvPolynomial.eval₂_eq']
    refine Valuation.map_sum_le _ fun d hd => ?_
    rw [map_mul, Fin.prod_univ_two, map_mul, map_pow, map_pow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc _ ≤ 1 * (WithZero.exp (-min 0 (projectiveVanishingOrder w j₁)) ^ a *
            WithZero.exp (-min 0 (projectiveVanishingOrder w j₂)) ^ a) :=
          mul_le_mul' (valuation_le_one_of_is_integral3 w (hθ _))
            (mul_le_mul' (hPowBound8 _ _ ((MvPolynomial.monomial_le_degreeOf 0 hd).trans h₀))
              (hPowBound8 _ _ ((MvPolynomial.monomial_le_degreeOf 1 hd).trans h₁)))
      _ = WithZero.exp (-B) := by
          rw [one_mul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, hBDef]
          congr 1
          simp only [nsmul_eq_mul]
          ring
  have hValEq : B ≤ projectiveVanishingOrder w (MvPolynomial.eval₂ θ ![j₁, j₂] P) := by
    by_cases h0 : w.valuation L (MvPolynomial.eval₂ θ ![j₁, j₂] P) = 0
    · simpa [projectiveVanishingOrder, h0] using hB
    · have := (WithZero.log_le_iff_le_exp h0).2 key
      rw [projectiveVanishingOrder]
      omega
  have hcast : (a : ℝ) * (min 0 (projectiveVanishingOrder w j₁ : ℝ) + min 0 (projectiveVanishingOrder w j₂ : ℝ)) = (B : ℝ) := by
    rw [hBDef]
    push_cast
    rfl
  rw [hcast]
  exact_mod_cast hValEq

end ArithmeticResults
