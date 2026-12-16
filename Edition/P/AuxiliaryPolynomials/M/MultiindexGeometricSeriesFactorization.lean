/- Reading edition
Proves geometricRatio p m T < 1 (p ≥ 2, T > 0), and splits ENNReal sums over Fin
n → ℕ inductively to factor ∑' β, y ^ (∑ j, c j * β j) as ∏ j, (1 - y ^ c j)⁻¹.
-/

import P.AuxiliaryPolynomials.W.WeightedExponentCountingEstimates

open scoped ENNReal

namespace ArithmeticCore.AuxiliaryPolynomials

theorem geometric_ratio_lt_one {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) : geometricRatio p m T < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem tsum_fin_succ_cons {n : ℕ} (F : (Fin (n + 1) → ℕ) → ℝ≥0∞) :
    ∑' α, F α = ∑' β : Fin n → ℕ, ∑' a : ℕ, F (Fin.cons a β) := by
  rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, ENNReal.tsum_prod']
  exact ENNReal.tsum_comm

theorem tsum_prod_eq_prod_tsum (n : ℕ) (f : Fin n → ℕ → ℝ≥0∞) :
    ∑' a : Fin n → ℕ, ∏ v, f v (a v) = ∏ v, ∑' k, f v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tsum_fin_succ_cons]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ih (fun j => f j.succ)]

theorem tsum_weighted_pow_eq_prod_inv {n : ℕ} (y : ℝ≥0∞) (c : Fin n → ℕ) :
    ∑' β : Fin n → ℕ, y ^ (∑ j, c j * β j) = ∏ j, (1 - y ^ c j)⁻¹ := by
  simp_rw [← Finset.prod_pow_eq_pow_sum, pow_mul]
  rw [tsum_prod_eq_prod_tsum n fun j k => (y ^ c j) ^ k]
  simp_rw [ENNReal.tsum_geometric]

end ArithmeticCore.AuxiliaryPolynomials
