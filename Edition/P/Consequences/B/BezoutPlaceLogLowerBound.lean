/- Reading edition
Uses a Bézout relation xP+yQ=c with common divisors dividing R to choose, at each place of
ℚ, a ratio whose normalized log sum dominates (n−2)log max(|x|,|y|) minus log B and
log|R|.
-/

module
public import P.Consequences.I.IntegralPointAndThueBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial ArithmeticCore.V StatementData ArithmeticResults.Curves2
private lemma finite_place_int_cast_le_one2 (w : FinitePlace ℚ) (z : ℤ) : w (z : ℚ) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun a b => FinitePlace.add_le w a b)

private lemma place_le_max_of_common_divisor_dvd (w : FinitePlace ℚ) {xCoord6 yCoord4 R : ℤ}
    (hDivides8 : ∀ q : ℤ, q ∣ xCoord6 → q ∣ yCoord4 → q ∣ R) : w (R : ℚ) ≤ max (w (xCoord6 : ℚ)) (w (yCoord4 : ℚ)) := by
  obtain ⟨k, hk⟩ := hDivides8 _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
  have hb : ((Int.gcd xCoord6 yCoord4 : ℤ) : ℚ) = xCoord6 * xCoord6.gcdA yCoord4 + yCoord4 * xCoord6.gcdB yCoord4 := by
    exact_mod_cast Int.gcd_eq_gcd_ab xCoord6 yCoord4
  calc w (R : ℚ) = w ((Int.gcd xCoord6 yCoord4 : ℤ) : ℚ) * w (k : ℚ) := by rw [hk, Int.cast_mul, map_mul]
    _ ≤ w ((Int.gcd xCoord6 yCoord4 : ℤ) : ℚ) * 1 :=
      mul_le_mul_of_nonneg_left (finite_place_int_cast_le_one2 w k) (apply_nonneg                 w _)
    _ = w ((xCoord6 : ℚ) * xCoord6.gcdA yCoord4 + yCoord4 * xCoord6.gcdB yCoord4) := by rw [mul_one, hb]
    _ ≤ max (w ((xCoord6 : ℚ) * xCoord6.gcdA yCoord4)) (w ((yCoord4 : ℚ) * xCoord6.gcdB yCoord4)) := FinitePlace.add_le w _ _
    _ ≤ max (w (xCoord6 : ℚ)) (w (yCoord4 : ℚ)) := by
      rw [map_mul, map_mul]
      exact max_le_max (mul_le_of_le_one_right (apply_nonneg w _)           (finite_place_int_cast_le_one2 w _))
        (mul_le_of_le_one_right (apply_nonneg w _) (finite_place_int_cast_le_one2                 w _))

private lemma place_factors_eq_one_of_mul_eq_one (w : FinitePlace ℚ) {a b : ℤ} (h : w ((a : ℚ) * b) = 1) :
    w (a : ℚ) = 1 ∧ w (b : ℚ) = 1 := by
  rw [map_mul] at h
  have ha := finite_place_int_cast_le_one2 w a
  have hb := finite_place_int_cast_le_one2 w b
  have ha0 := apply_nonneg w (a : ℚ)
  have hwbNonneg := apply_nonneg w (b : ℚ)
  exact ⟨le_antisymm ha (by nlinarith), le_antisymm hb (by nlinarith)⟩

private lemma place_add_one_eq_one_of_ne_one (w : FinitePlace ℚ) {a : ℤ} (h : w (a : ℚ) ≠ 1) : w ((a : ℚ) + 1) = 1 := by
  have hna : IsNonarchimedean (w : ℚ → ℝ) := fun u v => FinitePlace.add_le w u v
  have hlt : w (a : ℚ) < w 1 := by rw [map_one]; exact lt_of_le_of_ne (finite_place_int_cast_le_one2 w a) h
  rw [hna.add_eq_right_of_lt (map_neg_eq_map w) hlt, map_one]

private lemma exists_index_finite_place_log_bound (w : FinitePlace ℚ) {x y xCoord6 yCoord4 c R : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (hEuler : x * xCoord6 + y * yCoord4 = c) (hDivides8 : ∀ q : ℤ, q ∣ xCoord6 → q ∣ yCoord4 → q ∣ R) :
    ∃ i : Fin 4, ![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] i ≠ 0 ∧
      (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      Real.log (w (R : ℚ)) ≤ Real.log (w (![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] i)) := by
  suffices h : ∃ i : Fin 4, (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      w (R : ℚ) ≤ w (![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] i) by
    obtain ⟨i, hu, hle⟩ := h
    have hwRPos : 0 < w (R : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hR)
    exact ⟨i, FinitePlace.pos_iff.1 (hwRPos.trans_le hle), hu, Real.log_le_log hwRPos hle⟩
  have hxw : 0 < w (x : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hx)
  have hyw : 0 < w (y : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hy)
  have hx1 := finite_place_int_cast_le_one2 w x
  have hy1 := finite_place_int_cast_le_one2 w y
  have hR1 := finite_place_int_cast_le_one2 w R
  by_cases hc : w (c : ℚ) = 1
  · have hsum : (c : ℚ) = x * xCoord6 + y * yCoord4 := by exact_mod_cast hEuler.symm
    have hle := FinitePlace.add_le w ((x : ℚ) * xCoord6)   ((y : ℚ) * yCoord4)
    rw [← hsum, hc] at hle
    have hX : w ((x : ℚ) * xCoord6) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hx1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (finite_place_int_cast_le_one2                     w _))
    have hY : w ((y : ℚ) * yCoord4) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hy1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (finite_place_int_cast_le_one2                     w _))
    have hwUnitOr : w ((x : ℚ) * xCoord6) = 1 ∨ w ((y : ℚ)  * yCoord4) = 1 := by
      by_contra! h
      have := max_lt (lt_of_le_of_ne hX h.1) (lt_of_le_of_ne hY h.2)
      linarith
    rcases hwUnitOr with h | h
    · obtain ⟨hxu, hyu2⟩ := place_factors_eq_one_of_mul_eq_one                     w h
      by_cases hwBound7 : w (y : ℚ) = 1
      · refine ⟨1, fun _ => hwBound7, ?_⟩
        show w (R : ℚ) ≤ w (-(xCoord6 : ℚ) / y)
        rw [neg_div, map_neg_eq_map, map_div₀, hyu2,    hwBound7, div_one]
        exact hR1
      · have hy' := place_add_one_eq_one_of_ne_one w hwBound7
        refine ⟨3, fun _ => by simpa using hy', ?_⟩
        show w (R : ℚ) ≤ w (-(xCoord6 : ℚ) / (y + 1))
        rw [neg_div, map_neg_eq_map, map_div₀, hyu2,    hy', div_one]
        exact hR1
    · obtain ⟨hwBound7, hyu⟩ := place_factors_eq_one_of_mul_eq_one                 w h
      by_cases hxu : w (x : ℚ) = 1
      · refine ⟨0, fun _ => hxu, ?_⟩
        show w (R : ℚ) ≤ w ((yCoord4 : ℚ) / x)
        rw [map_div₀, hyu, hxu, div_one]
        exact hR1
      · have hx' := place_add_one_eq_one_of_ne_one w hxu
        refine ⟨2, fun _ => by simpa using hx', ?_⟩
        show w (R : ℚ) ≤ w ((yCoord4 : ℚ) / (x + 1))
        rw [map_div₀, hyu, hx', div_one]
        exact hR1
  · have key := place_le_max_of_common_divisor_dvd w hDivides8
    by_cases hxy : w (xCoord6 : ℚ) ≤ w (yCoord4 : ℚ)
    · refine ⟨0, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w ((yCoord4 : ℚ) / x)
      rw [map_div₀]
      exact (key.trans (max_le hxy le_rfl)).trans (le_div_self (apply_nonneg w _) hxw hx1)
    · refine ⟨1, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w (-(xCoord6 : ℚ) / y)
      rw [neg_div, map_neg_eq_map, map_div₀]
      exact (key.trans (max_le le_rfl (le_of_not_ge hxy))).trans (le_div_self (apply_nonneg w _) hyw hy1)

private lemma exists_index_archimedean_log_bound {n : ℕ} (hn : 1 ≤ n) {x y xCoord6 yCoord4 : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hMaxBound14 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(xCoord6 : ℝ)| |(yCoord4 : ℝ)|) :
    ∃ i : Fin 4, ![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] i ≠ 0 ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B ≤
      Real.log |(((![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] i : ℚ)) : ℝ)| := by
  have hxa : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  have hya : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
  have hxLeMax : |(x : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_left _ _
  have hyLeMax : |(y : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := hxa.trans hxLeMax
  have hMaxPos : (0 : ℝ) < max |(x : ℝ)| |(y : ℝ)| := zero_lt_one.trans_le hM1
  have hMaxNonneg : (0 : ℝ) ≤ max |(xCoord6 : ℝ)| |(yCoord4 : ℝ)| := le_max_of_le_left (abs_nonneg _)
  have hScaledMaxPos : 0 < B * max |(xCoord6 : ℝ)| |(yCoord4 : ℝ)| := zero_lt_one.trans_le ((one_le_pow₀ hM1).trans hMaxBound14)
  have hG : (0 : ℝ) < max |(xCoord6 : ℝ)| |(yCoord4 : ℝ)| := by
    rcases hMaxNonneg.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hScaledMaxPos; exact absurd hScaledMaxPos (lt_irrefl 0)
  have hB : 0 < B := by
    by_contra! h
    nlinarith
  have hLogBound : ((n : ℝ) - 1) * Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
      Real.log B + Real.log (max |(xCoord6 : ℝ)| |(yCoord4 : ℝ)|) := by
    have h := Real.log_le_log (pow_pos hMaxPos _) hMaxBound14
    rw [Real.log_pow, Real.log_mul hB.ne' hG.ne', Nat.cast_sub hn, Nat.cast_one] at h
    exact h
  have main : ∀ t : ℝ, max |(xCoord6 : ℝ)| |(yCoord4 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ t →
      ((n : ℝ) - 2) * Real.log (max |(x : ℝ)| |(y : ℝ)|) - Real.log B ≤ Real.log t := by
    intro t ht
    have h1 := Real.log_le_log (div_pos hG hMaxPos) ht
    rw [Real.log_div hG.ne' hMaxPos.ne'] at h1
    linarith
  by_cases h : |(xCoord6 : ℝ)| ≤ |(yCoord4 : ℝ)|
  · have hq : max |(xCoord6 : ℝ)| |(yCoord4 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |(((yCoord4 : ℚ) / x : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, max_eq_right h]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hxa) hxLeMax
    refine ⟨0, ?_, main _ hq⟩
    show (yCoord4 : ℚ) / x ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG hMaxPos))
  · have hq : max |(xCoord6 : ℝ)| |(yCoord4 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |((-(xCoord6 : ℚ) / y : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, abs_neg, max_eq_left (le_of_not_ge h)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hya) hyLeMax
    refine ⟨1, ?_, main _ hq⟩
    show -(xCoord6 : ℚ) / y ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG hMaxPos))

theorem log_abs_le_normalized_place_sum {n : ℕ} (hn : 1 ≤ n) {x y xCoord6 yCoord4 c R : ℤ} {B : ℝ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hR : R ≠ 0) (hEuler : x * xCoord6 + y * yCoord4 = c) (hDivides8 : ∀ q : ℤ, q ∣ xCoord6 → q ∣ yCoord4 → q ∣ R)
    (hMaxBound14 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(xCoord6 : ℝ)| |(yCoord4 : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ v, ![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] (a v) ≠ 0) ∧
      (∀ w, ![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] (b w) ≠ 0) ∧
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        normalizedPlaceLogSum (fun v => ![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] (a v))
          (fun w => ![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] (b w)) := by
  classical
  obtain ⟨i₀, hiZeroMem2, hi₀⟩ := exists_index_archimedean_log_bound hn hx hy hMaxBound14
  choose b hb using fun w : FinitePlace ℚ => exists_index_finite_place_log_bound w hx hy hR hEuler hDivides8
  refine ⟨fun _ => i₀, b, fun _ => hiZeroMem2, fun w => (hb w).1, fun w hw => (hb w).2.1 hw, ?_⟩
  have hRNeZero : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  have hFiniteLogSum : ∑ᶠ w : FinitePlace ℚ, Real.log (w (R : ℚ)) = -Real.log |(R : ℝ)| := by
    rw [← Real.log_finprod (fun w => FinitePlace.pos_iff.2 hRNeZero), FinitePlace.prod_eq_inv_abs_norm hRNeZero,
      Algebra.norm_self, MonoidHom.id_apply]
    push_cast
    rw [Real.log_inv]
  have hfin : -Real.log |(R : ℝ)| ≤ ∑ᶠ w : FinitePlace ℚ,
      Real.log (w (![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] (b w))) := by
    rw [← hFiniteLogSum]
    refine finsum_le_finsum ?_ ?_ fun w => (hb w).2.2
    · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hRNeZero) fun w hw => ?_
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      exact fun h => hw (by rw [h, Real.log_one])
    · have hS : ∀ i : Fin 4, (Function.support fun w : FinitePlace ℚ =>
          Real.log (w (![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] i))).Finite := by
        intro i
        by_cases h0 : ![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] i = 0
        · simp [h0]
        · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
          simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
          exact fun h => hw (by rw [h, Real.log_one])
      exact (Set.finite_iUnion hS).subset fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have hInfMult : (default : InfinitePlace ℚ).mult = 1 := by
    exact InfinitePlace.mult_isReal ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  rw [normalizedPlaceLogSum, Fintype.sum_unique, hInfMult, Module.finrank_self, Nat.cast_one, one_mul, div_one,
    Rat.infinitePlace_apply]
  dsimp only
  rw [Rat.cast_abs]
  linarith

theorem height_lower_bound_via_place_sum {n : ℕ} (hn : 1 ≤ n) {x y xCoord6 yCoord4 c R : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (hEuler : x * xCoord6 + y * yCoord4 = c) (hDivides8 : ∀ q : ℤ, q ∣ xCoord6 → q ∣ yCoord4 → q ∣ R)
    (hMaxBound14 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(xCoord6 : ℝ)| |(yCoord4 : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        normalizedPlaceLogSum (fun v => ![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] (a v))
          (fun w => ![(yCoord4 : ℚ) / x, -xCoord6 / y, yCoord4 / (x + 1), -xCoord6 / (y + 1)] (b w)) := by
  obtain ⟨a, b, -, -, h⟩ := log_abs_le_normalized_place_sum hn hx hy hR hEuler hDivides8 hMaxBound14
  exact ⟨a, b, h⟩
end ArithmeticResults.Integral
