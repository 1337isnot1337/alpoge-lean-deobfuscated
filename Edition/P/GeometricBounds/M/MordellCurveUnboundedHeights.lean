/- Reading edition
Iterates tangent doubling on y² = x³ − 2 from an explicit rational point, tracking the
2-adic valuation of x to show heights are unbounded, then transfers this to an octic.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace unbounded_heights_on_mordell

def tangentSlope (u v : ℚ) : ℚ := 3 * u ^ 2 / (2 * v)

def doublePoint (p : ℚ × ℚ) : ℚ × ℚ :=
  (tangentSlope p.1 p.2 ^ 2 - 2 * p.1, tangentSlope p.1 p.2 * (p.1 - (tangentSlope p.1 p.2 ^ 2 - 2 * p.1)) - p.2)

def point2 : ℕ → ℚ × ℚ
  | 0 => (129 / 100, -383 / 1000)
  | k + 1 => doublePoint (point2 k)

lemma tangent_slope_mul_two_mul {u v : ℚ} (hWitness : v ≠ 0) : tangentSlope u v * (2 * v) = 3 * u ^ 2 := by
  unfold tangentSlope; field_simp

lemma doubling_on_curve {u v : ℚ} (hWitness : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) :
    (doublePoint (u, v)).2 ^ 2 = (doublePoint (u, v)).1 ^ 3 - 2 := by
  have h2 := tangent_slope_mul_two_mul (u := u) hWitness
  simp only [doublePoint]
  linear_combination h + (tangentSlope u v ^ 2 - 3 * u) * h2

lemma doubling_x_formula {u v : ℚ} (hWitness : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) :
    (doublePoint (u, v)).1 = (u ^ 4 + 16 * u) / (4 * v ^ 2) := by
  have h2 := tangent_slope_mul_two_mul (u := u) hWitness
  simp only [doublePoint]
  rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hWitness))]
  linear_combination (2 * tangentSlope u v * v + 3 * u ^ 2) * h2 - 8 * u * h

lemma padic_val_rat_two_self : padicValRat 2 (2 : ℚ) = 1 := by
  simpa using padicValRat.self (p := 2) (by norm_num)

lemma padicValRat_two_pow (k : ℕ) : padicValRat 2 ((2 : ℚ) ^ k) = k := by
  rw [padicValRat.pow, padic_val_rat_two_self, mul_one]

lemma padicValRat_two_odd (n : ℕ) (hn : ¬ 2 ∣ n) : padicValRat 2 (n : ℚ) = 0 := by
  rw [← padicValRat_of_nat, padicValNat.eq_zero_of_not_dvd hn, Nat.cast_zero]

lemma add_ne_zero_and_val_eq_of_val_lt {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) (h : padicValRat 2 q < padicValRat 2 r) :
    q + r ≠ 0 ∧ padicValRat 2 (q + r) = padicValRat 2 q := by
  have hs : q + r ≠ 0 := by
    intro h0
    have e : r = -q := by linear_combination h0
    rw [e, padicValRat.neg] at h
    exact lt_irrefl _ h
  exact ⟨hs, padicValRat.add_eq_of_lt hs hq hr h⟩

lemma padicValRat_doubling_x {u v : ℚ} (hWitness : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) {n : ℤ} (hn : n < 0)
    (hu : padicValRat 2 u = n) : padicValRat 2 (doublePoint (u, v)).1 = n - 2 := by
  have u0 : u ≠ 0 := by
    rintro rfl
    simp at hu
    omega
  have hSixteenPow : (16 : ℚ) = 2 ^ 4 := by norm_num
  have hFourPow : (4 : ℚ) = 2 ^ 2 := by norm_num
  have hPadicV2 : padicValRat 2 (v ^ 2) = 3 * n := by
    have a := add_ne_zero_and_val_eq_of_val_lt (q := u ^ 3) (r := -2) (pow_ne_zero 3 u0) (by norm_num)
      (by rw [padicValRat.pow, hu, padicValRat.neg, padic_val_rat_two_self]; push_cast; omega)
    rw [h, sub_eq_add_neg, a.2, padicValRat.pow, hu]
    push_cast; ring
  have hs := add_ne_zero_and_val_eq_of_val_lt (q := u ^ 4) (r := 16 * u) (pow_ne_zero 4 u0) (mul_ne_zero (by norm_num) u0)
    (by rw [padicValRat.pow, padicValRat.mul (by norm_num) u0, hu, hSixteenPow, padicValRat_two_pow]
        push_cast; omega)
  rw [doubling_x_formula hWitness h, padicValRat.div hs.1 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hWitness)), hs.2,
    padicValRat.mul (by norm_num) (pow_ne_zero 2 hWitness), hPadicV2, padicValRat.pow, hu, hFourPow, padicValRat_two_pow]
  push_cast; ring

lemma doubling_y_ne_zero {u v : ℚ} (hWitness : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) {n : ℤ} (hn : n < 0)
    (hu : padicValRat 2 u = n) : (doublePoint (u, v)).2 ≠ 0 := by
  intro h0
  have hc := doubling_on_curve hWitness h
  rw [h0] at hc
  have h3 : (doublePoint (u, v)).1 ^ 3 = 2 := by linear_combination -hc
  have := congrArg (padicValRat 2) h3
  rw [padicValRat.pow, padicValRat_doubling_x hWitness h hn hu, padic_val_rat_two_self] at this
  push_cast at this
  omega

lemma iterate_on_curve_and_val (k : ℕ) : (point2 k).2 ≠ 0 ∧ (point2 k).2 ^ 2 = (point2 k).1 ^ 3 - 2 ∧
    padicValRat 2 (point2 k).1 = -2 - 2 * k := by
  induction k with
  | zero =>
    refine ⟨by norm_num [point2], by norm_num [point2], ?_⟩
    have e : (point2 0).1 = ((129 : ℕ) : ℚ) / ((25 : ℕ) : ℚ) / 2 ^ 2 := by norm_num [point2]
    rw [e, padicValRat.div (by norm_num) (by norm_num), padicValRat.div (by norm_num) (by norm_num),
      padicValRat_two_odd 129 (by norm_num), padicValRat_two_odd 25 (by norm_num), padicValRat_two_pow]
    norm_num
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hn : (-2 - 2 * (k : ℤ)) < 0 := by omega
    have e : point2 (k + 1) = doublePoint ((point2 k).1, (point2 k).2) := rfl
    rw [e]
    refine ⟨doubling_y_ne_zero h1 h2 hn h3, doubling_on_curve h1 h2, ?_⟩
    rw [padicValRat_doubling_x h1 h2 hn h3]
    push_cast; ring

lemma two_pow_le_den {q : ℚ} {m : ℕ} (h : padicValRat 2 q = -(m : ℤ)) : 2 ^ m ≤ q.den := by
  have hd : padicValRat 2 q = padicValInt 2 q.num - padicValNat 2 q.den := rfl
  have hm : m ≤ padicValNat 2 q.den := by
    have : (0 : ℤ) ≤ padicValInt 2 q.num := Nat.cast_nonneg _
    omega
  exact (Nat.pow_le_pow_right (by norm_num) hm).trans (Nat.le_of_dvd q.den_pos pow_padicValNat_dvd)

lemma log_den_le_logHeight (q : ℚ) : Real.log q.den ≤ logHeight₁ q := by
  rw [Rat.logHeight₁_eq_log_max]
  exact Real.log_le_log (by exact_mod_cast q.den_pos) (by exact_mod_cast le_max_right _ _)

lemma den_isSquare_of_on_curve {u v : ℚ} (h : v ^ 2 = u ^ 3 - 2) : IsSquare u.den := by
  have e : v.den ^ 2 = u.den ^ 3 := by
    have := congrArg Rat.den h
    rwa [Rat.den_pow, Rat.sub_ofNat_den, Rat.den_pow] at this
  have hd : u.den ∣ v.den := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, e]
    exact Dvd.intro u.den (by ring)
  obtain ⟨r, hr⟩ := hd
  refine ⟨r, ?_⟩
  have hpos := u.den_pos
  have : u.den ^ 2 * u.den = u.den ^ 2 * (r * r) := by
    calc u.den ^ 2 * u.den = u.den ^ 3 := by ring
      _ = (u.den * r) ^ 2 := by rw [← hr, e]
      _ = u.den ^ 2 * (r * r) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma exists_cubic_point_of_large_height (M : ℝ) : ∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = u ^ 3 - 2 ∧ IsSquare u.den ∧
    M ≤ logHeight₁ u := by
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_ge (M / Real.log 2)
  obtain ⟨h1, h2, h3⟩ := iterate_on_curve_and_val k
  refine ⟨_, _, h1, h2, den_isSquare_of_on_curve h2, ?_⟩
  have hm : padicValRat 2 (point2 k).1 = -((2 * k + 2 : ℕ) : ℤ) := by rw [h3]; push_cast; ring
  have hd := two_pow_le_den hm
  calc M ≤ k * Real.log 2 := by rwa [div_le_iff₀ hLogTwoPos] at hk
    _ ≤ ((2 * k + 2 : ℕ) : ℝ) * Real.log 2 := by
        gcongr
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    _ = Real.log ((2 : ℝ) ^ (2 * k + 2)) := by rw [Real.log_pow]
    _ ≤ Real.log ((point2 k).1.den) := Real.log_le_log (by positivity) (by exact_mod_cast hd)
    _ ≤ _ := log_den_le_logHeight _

lemma aeval_octic_shift {u : ℚ} (hu : u ≠ 3) :
    aeval ((u - 3)⁻¹ - 1) quarticPolynomial2 * (u - 3) ^ 4 = u ^ 3 - 2 := by
  have hs : u - 3 ≠ 0 := sub_ne_zero.mpr hu
  simp only [quarticPolynomial2, map_add, map_mul, map_pow, aeval_X, map_ofNat]
  field_simp
  ring

end unbounded_heights_on_mordell

theorem unbounded_heights_on_mordell : UnboundedRationalPointHeights := by
  intro M
  refine ⟨unbounded_heights_on_mordell.exists_cubic_point_of_large_height M, ?_⟩
  set T : ℝ := (totalWeight ℚ : ℝ) * Real.log 2 with hT
  have hTNonneg : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  obtain ⟨u, v, hWitness, h, -, hM⟩ :=
    unbounded_heights_on_mordell.exists_cubic_point_of_large_height (max M 0 + 2 * T + logHeight₁ (3 : ℚ) + 1)
  have hu : u ≠ 3 := by
    rintro rfl
    linarith [le_max_right M 0]
  have hs : u - 3 ≠ 0 := sub_ne_zero.mpr hu
  refine ⟨(u - 3)⁻¹ - 1, v / (u - 3) ^ 2, div_ne_zero hWitness (pow_ne_zero 2 hs), ?_, ?_⟩
  · have key := unbounded_heights_on_mordell.aeval_octic_shift hu
    rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hs)), h, ← key]
    ring
  · have a1 := logHeight₁_add_le (u - 3) (3 : ℚ)
    have a2 := logHeight₁_add_le ((u - 3)⁻¹ - 1) (1 : ℚ)
    rw [sub_add_cancel] at a1 a2
    rw [logHeight₁_inv, logHeight₁_one] at a2
    linarith [le_max_left M 0]

end ArithmeticCore.MilnorWood2.Algebra3
