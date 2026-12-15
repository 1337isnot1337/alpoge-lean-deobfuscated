/- Reading edition
Derives a Hall type bound |x| ≤ C·|x³−y²|^(2+1/(m+1)) from an abc inequality, via a power
bound on x and the algebra of the exponent ε = 1/(36c+5).
-/

module
public import P.Consequences.E.ExplicitAbcCorollaryDependencies

public section

namespace ArithmeticResults

open StatementData

private lemma abc_mono_constant {ε K K' : ℝ} (h : AbcInequalityAt ε K) (hK : K ≤ K') : AbcInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma abs_cube_le_max (x y k : ℤ) :
    |(x : ℝ)| ^ 3 ≤ ((max (max (|x| ^ 3) (y ^ 2)) |k| : ℤ) : ℝ) := by
  have h : |x| ^ 3 ≤ max (max (|x| ^ 3) (y ^ 2)) |k| :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  exact_mod_cast h

private lemma hall_power_bound_of_abc (ε K : ℝ) (hε : ε < 1 / 5) (hK : HallPowerBound ε K) (x y : ℤ)
    (hxy : x ^ 3 ≠ y ^ 2) :
    |(x : ℝ)| ^ ((1 - 5 * ε) / 2) ≤ K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε) := by
  have he : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have h1 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) ≤
      ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) :=
    Real.rpow_le_rpow (by positivity) (abs_cube_le_max x y _) he
  have h2 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) = |(x : ℝ)| ^ ((1 - 5 * ε) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  rw [← h2]
  exact h1.trans (hK x y hxy)

private lemma hall_exponent_eq (c : ℝ) (hc : 0 < c) :
    (1 - 5 * (1 / (36 * c + 5))) / 2 = 18 * c / (36 * c + 5) := by
  have h : 36 * c + 5 ≠ 0 := by linarith
  field_simp
  ring

private lemma rescaled_factor_eq_two_add_inv_three_mul (c : ℝ) (hc : 0 < c) :
    (1 + 1 / (36 * c + 5)) * ((36 * c + 5) / (18 * c)) = 2 + 1 / (3 * c) := by
  have h : 36 * c + 5 ≠ 0 := by linarith
  have h' : c ≠ 0 := hc.ne'
  field_simp
  ring

theorem abc_implies_hall_bound : FirstPrimaryOfHallInputs := by
  intro hInt hApprox K hK m x y hxy
  set ε : ℝ := 1 / ((szpiroIndex2 m : ℝ) + 1) with hε
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set c : ℝ := (m : ℝ) + 1 with hc
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hEpsAux : ε = 1 / (36 * c + 5) := by
    rw [hε, hc, szpiroIndex2]
    push_cast
    ring
  have hε0 : 0 < ε := by rw [hEpsAux]; positivity
  have hEpsSmall : ε < 1 / 5 := by
    rw [hEpsAux, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  set K' : ℕ := max (K (szpiroIndex2 m)) 1 with hK'
  have hK1 : (1 : ℝ) ≤ K' := by exact_mod_cast le_max_right _ _
  have hParameterBounds3 : AbcInequalityAt ε K' :=
    abc_mono_constant (hK (szpiroIndex2 m)) (by exact_mod_cast le_max_left _ _)
  have hBound10 : HallPowerBound ε K' := hApprox ε K' hε0 hEpsSmall hK1 (hInt ε K' hParameterBounds3)
  set a : ℝ := (1 - 5 * ε) / 2 with ha
  have haEq : a = 18 * c / (36 * c + 5) := by rw [ha, hEpsAux]; exact hall_exponent_eq c hc0
  have ha0 : 0 < a := by rw [haEq]; positivity
  have hInvAux5 : a⁻¹ = (36 * c + 5) / (18 * c) := by rw [haEq, inv_div]
  have hInvLeThree : a⁻¹ ≤ 3 := by
    rw [hInvAux5, div_le_iff₀ (by positivity)]
    linarith
  have hExp : (1 + ε) * a⁻¹ = 2 + 1 / (3 * c) := by
    rw [hInvAux5, hEpsAux]; exact rescaled_factor_eq_two_add_inv_three_mul c hc0
  set k : ℝ := |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| with hk
  have hkBound5 : 1 ≤ k := by
    have h : (1 : ℤ) ≤ |x ^ 3 - y ^ 2| := Int.one_le_abs (sub_ne_zero.mpr hxy)
    rw [hk, ← Int.cast_abs]
    exact_mod_cast h
  have hkReal : 0 < k := by linarith
  have hMainBound : |(x : ℝ)| ^ a ≤ K' * k ^ (1 + ε) := hall_power_bound_of_abc ε K' hEpsSmall hBound10 x y hxy
  have hK0 : (0 : ℝ) ≤ K' := by linarith
  have hconst : ((hallConstant K m : ℕ) : ℝ) = (K' : ℝ) ^ (3 : ℝ) := by
    rw [hallConstant, ← hK']
    push_cast
    exact (Real.rpow_natCast (K' : ℝ) 3).symm
  have hKUpper : (K' : ℝ) ^ a⁻¹ ≤ (K' : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hK1 hInvLeThree
  have hkle : k ^ (2 + 1 / (3 * c)) ≤ k ^ (2 + 1 / c) := by
    refine Real.rpow_le_rpow_of_exponent_le hkBound5 ?_
    have : 1 / (3 * c) ≤ 1 / c := one_div_le_one_div_of_le hc0 (by linarith)
    linarith
  rw [hconst]
  calc |(x : ℝ)| = (|(x : ℝ)| ^ a) ^ a⁻¹ :=
        (Real.rpow_rpow_inv (abs_nonneg _) ha0.ne').symm
    _ ≤ (K' * k ^ (1 + ε)) ^ a⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hMainBound (inv_nonneg.mpr ha0.le)
    _ = (K' : ℝ) ^ a⁻¹ * k ^ ((1 + ε) * a⁻¹) := by
        rw [Real.mul_rpow hK0 (Real.rpow_nonneg hkReal.le _), ← Real.rpow_mul hkReal.le]
    _ = (K' : ℝ) ^ a⁻¹ * k ^ (2 + 1 / (3 * c)) := by rw [hExp]
    _ ≤ (K' : ℝ) ^ (3 : ℝ) * k ^ (2 + 1 / c) :=
        mul_le_mul hKUpper hkle (Real.rpow_nonneg hkReal.le _) (Real.rpow_nonneg hK0 _)

end ArithmeticResults
