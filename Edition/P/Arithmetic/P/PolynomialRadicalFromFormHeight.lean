/- Reading edition
Specializes homogenization at the second coordinate one and bounds coefficient logarithms
and exponentials to derive a polynomial radical inequality from squarefree form heights.
-/

module
public import P.Arithmetic.P.PolynomialRadicalAndPrimePartEstimates
import P.Arithmetic.P.PolynomialValueHeightAndSieveCorollaries

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults Polynomial

namespace PolynomialRadicalFromFormHeight

theorem weighted_homogenization_one (f : ℤ[X]) (m : ℤ) : homogenizedEval2 f m 1 = f.eval m := by
  simp only [homogenizedEval2, one_pow, mul_one, eval_eq_sum_range]

theorem log_max_one_abs_cast_le {c : ℤ} {H : ℕ} (hc : |c| ≤ (H : ℤ)) :
    Real.log (max 1 |(c : ℝ)|) ≤ (H : ℝ) := by
  have hcR : |(c : ℝ)| ≤ (H : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hc
  have hpos : (0 : ℝ) < max 1 |(c : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hle : max 1 |(c : ℝ)| ≤ (H : ℝ) + 1 :=
    max_le (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]) (by linarith)
  calc Real.log (max 1 |(c : ℝ)|) ≤ Real.log ((H : ℝ) + 1) := Real.log_le_log hpos hle
    _ ≤ (H : ℝ) + 1 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = H := by ring

theorem exp_le_three_rpow {x : ℝ} (hx : 0 ≤ x) : Real.exp x ≤ (3 : ℝ) ^ x := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h1 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  exact Real.exp_le_exp.mpr (by nlinarith)

end PolynomialRadicalFromFormHeight

open PolynomialRadicalFromFormHeight in
theorem poly_radical_of_form_height : PolynomialRadicalFromFormHeight := by
  intro T hT f hsep hd H hH j m hm hf
  set d := f.natDegree
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hδ : 1 / ((j : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hA : (0 : ℝ) ≤ (T (d + 1) j : ℝ) := Nat.cast_nonneg _
  have hF := hT (d + 1) j (by omega)
  have hRealization : homogenizedEval2 f m 1 = f.eval m := weighted_homogenization_one f m
  have key := ArithmeticCore.PolynomialValues2.exp_radical_bound_of_form_bound (n := d) hd hδ hA hF rfl hsep
    (B := (H : ℝ)) (fun i => log_max_one_abs_cast_le (hH i)) (a := m) (b := 1) isCoprime_one_right
    (by rw [hRealization, one_mul]; exact hf)
  have hmax : max |(m : ℝ)| |((1 : ℤ) : ℝ)| = |(m : ℝ)| := by
    rw [Int.cast_one, abs_one, max_eq_left]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs hm
  rw [hmax, hRealization, one_mul] at key
  set e : ℝ := (d : ℝ) - 1 - 1 / ((j : ℝ) + 1) with he
  set K : ℝ := (T (d + 1) j : ℝ) * (1 + (H : ℝ)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hed : e ≤ d := by
    have : 0 ≤ 1 / ((j : ℝ) + 1) := by positivity
    rw [he]; linarith
  have hExp : Real.exp (e * K) ≤ (polyRadicalConstant T d H j : ℝ) := by
    have hc : (polyRadicalConstant T d H j : ℝ) = (3 : ℝ) ^ ((d : ℝ) * K) := by
      rw [hK, polyRadicalConstant, Nat.cast_pow, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [hc]
    by_cases he0 : 0 ≤ e * K
    · calc Real.exp (e * K) ≤ (3 : ℝ) ^ (e * K) := exp_le_three_rpow he0
        _ ≤ (3 : ℝ) ^ ((d : ℝ) * K) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hed hK0)
    · calc Real.exp (e * K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        _ ≤ (3 : ℝ) ^ ((d : ℝ) * K) := Real.one_le_rpow (by norm_num) (by positivity)
  have hMemRadical : (0 : ℝ) ≤ (abcRadical (f.eval m).natAbs : ℝ) := Nat.cast_nonneg _
  have hKey7 : |(m : ℝ)| ^ e ≤ Real.exp (e * K) * (abcRadical (f.eval m).natAbs : ℝ) := by
    have h2 : Real.exp (-(e * (T (d + 1) j : ℝ) * (1 + (H : ℝ)))) * Real.exp (e * K) = 1 := by
      rw [← Real.exp_add, hK]; ring_nf; exact Real.exp_zero
    calc |(m : ℝ)| ^ e
        = Real.exp (e * K) * (Real.exp (-(e * (T (d + 1) j : ℝ) * (1 + (H : ℝ)))) * |(m : ℝ)| ^ e) := by
          rw [← mul_assoc, mul_comm (Real.exp (e * K)), h2, one_mul]
      _ ≤ Real.exp (e * K) * (abcRadical (f.eval m).natAbs : ℝ) :=
          mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
  exact hKey7.trans (mul_le_mul_of_nonneg_right hExp hMemRadical)

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
