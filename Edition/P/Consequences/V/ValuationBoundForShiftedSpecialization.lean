/- Reading edition
Combines integral translated coefficients and a weighted degree lower bound to control the
valuation of each coefficient after specialization and translation.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open scoped NNReal

private lemma pow_le_rpow_of_le_mul {r : ℝ≥0} (hr1 : r ≤ 1) {M w k : ℕ} (hw : 0 < w)
    (h : M ≤ w * k) : r ^ k ≤ r ^ ((M : ℝ) / w) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_pow, NNReal.coe_rpow, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge' r.2 hr1 (by positivity)
  rw [div_le_iff₀ (by exact_mod_cast hw)]
  exact_mod_cast (by linarith : M ≤ k * w)

private lemma specialize_comp_add_eq_translate {K : Type*} [Field K] (P : MvPolynomial (Fin 2) K) (x₀ a : K) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp (RingHom.id K))
      ![Polynomial.C a, Polynomial.X] P).comp (Polynomial.X + Polynomial.C x₀) =
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C (a - x₀), Polynomial.X]
      (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, Polynomial.add_comp, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.mul_comp, hp]
    congr 1
    fin_cases i <;> simp

theorem valuation_shifted_coeff_mul_pow_le {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (P : MvPolynomial (Fin 2) K) (x₀ a : K) (w M : ℕ) (hw : 0 < w) (r : ℝ≥0) (hr1 : r ≤ 1)
    (hint : ∀ m, v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀) P).coeff m)
      ≤ 1)
    (hCoeff29 : ∀ m, (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀) P).coeff m ≠ 0 →
      M ≤ w * m 0 + w * m 1)
    (ha : v (a - x₀) ≤ r) (n : ℕ) :
    v (((MvPolynomial.eval₂Hom (Polynomial.C.comp (RingHom.id K))
      ![Polynomial.C a, Polynomial.X] P).comp (Polynomial.X + Polynomial.C x₀)).coeff n) * r ^ n ≤
      r ^ ((M : ℝ) / w) := by
  rw [specialize_comp_add_eq_translate, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  set Q := MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀) P with hQ
  have hTermValBound : ∀ m ∈ Q.support, v ((Polynomial.C (Q.coeff m) * ∏ i, (![Polynomial.C (a - x₀),
      Polynomial.X] i) ^ m i).coeff n) * r ^ n ≤ r ^ ((M : ℝ) / w) := by
    intro m hm
    have hM := hCoeff29 m (MvPolynomial.mem_support_iff.mp hm)
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hn
    · subst hn
      calc v (Q.coeff m * (a - x₀) ^ m 0) * r ^ m 1
          ≤ 1 * r ^ m 0 * r ^ m 1 := by
            rw [map_mul, map_pow]
            gcongr
            exact hint m
        _ = r ^ (m 0 + m 1) := by rw [one_mul, pow_add]
        _ ≤ r ^ ((M : ℝ) / w) := pow_le_rpow_of_le_mul hr1 hw (by rw [mul_add]; exact hM)
    · simp
  by_cases hr : r ^ n = 0
  · rw [hr, mul_zero]
    exact zero_le
  · rw [← le_div_iff₀ (pos_iff_ne_zero.mpr hr)]
    refine Valuation.map_sum_le v fun m hm => ?_
    rw [le_div_iff₀ (pos_iff_ne_zero.mpr hr)]
    exact hTermValBound m hm

end ArithmeticResults.DegreeTheory
