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

private lemma place_le_max_of_common_divisor_dvd (w : FinitePlace ℚ) {pNum qNum R : ℤ}
    (hDivEq2 : ∀ q : ℤ, q ∣ pNum → q ∣ qNum → q ∣ R) : w (R : ℚ) ≤ max (w (pNum : ℚ)) (w (qNum : ℚ)) := by
  obtain ⟨k, hk⟩ := hDivEq2 _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
  have hb : ((Int.gcd pNum qNum : ℤ) : ℚ) = pNum * pNum.gcdA qNum + qNum * pNum.gcdB qNum := by
    exact_mod_cast Int.gcd_eq_gcd_ab pNum qNum
  calc w (R : ℚ) = w ((Int.gcd pNum qNum : ℤ) : ℚ) * w (k : ℚ) := by rw [hk, Int.cast_mul, map_mul]
    _ ≤ w ((Int.gcd pNum qNum : ℤ) : ℚ) * 1 :=
      mul_le_mul_of_nonneg_left (finite_place_int_cast_le_one2 w k) (apply_nonneg                 w _)
    _ = w ((pNum : ℚ) * pNum.gcdA qNum + qNum * pNum.gcdB qNum) := by rw [mul_one, hb]
    _ ≤ max (w ((pNum : ℚ) * pNum.gcdA qNum)) (w ((qNum : ℚ) * pNum.gcdB qNum)) := FinitePlace.add_le w _ _
    _ ≤ max (w (pNum : ℚ)) (w (qNum : ℚ)) := by
      rw [map_mul, map_mul]
      exact max_le_max (mul_le_of_le_one_right (apply_nonneg w _)           (finite_place_int_cast_le_one2 w _))
        (mul_le_of_le_one_right (apply_nonneg w _) (finite_place_int_cast_le_one2                 w _))

private lemma place_factors_eq_one_of_mul_eq_one (w : FinitePlace ℚ) {a b : ℤ} (h : w ((a : ℚ) * b) = 1) :
    w (a : ℚ) = 1 ∧ w (b : ℚ) = 1 := by
  rw [map_mul] at h
  have ha := finite_place_int_cast_le_one2 w a
  have hb := finite_place_int_cast_le_one2 w b
  have ha0 := apply_nonneg w (a : ℚ)
  have hNonneg6 := apply_nonneg w (b : ℚ)
  exact ⟨le_antisymm ha (by nlinarith), le_antisymm hb (by nlinarith)⟩

private lemma place_add_one_eq_one_of_ne_one (w : FinitePlace ℚ) {a : ℤ} (h : w (a : ℚ) ≠ 1) : w ((a : ℚ) + 1) = 1 := by
  have hna : IsNonarchimedean (w : ℚ → ℝ) := fun u v => FinitePlace.add_le w u v
  have hlt : w (a : ℚ) < w 1 := by rw [map_one]; exact lt_of_le_of_ne (finite_place_int_cast_le_one2 w a) h
  rw [hna.add_eq_right_of_lt (map_neg_eq_map w) hlt, map_one]

private lemma exists_index_finite_place_log_bound (w : FinitePlace ℚ) {x y pNum qNum c R : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (hEuler : x * pNum + y * qNum = c) (hDivEq2 : ∀ q : ℤ, q ∣ pNum → q ∣ qNum → q ∣ R) :
    ∃ i : Fin 4, ![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] i ≠ 0 ∧
      (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      Real.log (w (R : ℚ)) ≤ Real.log (w (![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] i)) := by
  suffices h : ∃ i : Fin 4, (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      w (R : ℚ) ≤ w (![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] i) by
    obtain ⟨i, hu, hle⟩ := h
    have hRAux5 : 0 < w (R : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hR)
    exact ⟨i, FinitePlace.pos_iff.1 (hRAux5.trans_le hle), hu, Real.log_le_log hRAux5 hle⟩
  have hxw : 0 < w (x : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hx)
  have hyw : 0 < w (y : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hy)
  have hx1 := finite_place_int_cast_le_one2 w x
  have hy1 := finite_place_int_cast_le_one2 w y
  have hR1 := finite_place_int_cast_le_one2 w R
  by_cases hc : w (c : ℚ) = 1
  · have hsum : (c : ℚ) = x * pNum + y * qNum := by exact_mod_cast hEuler.symm
    have hle := FinitePlace.add_le w ((x : ℚ) * pNum)   ((y : ℚ) * qNum)
    rw [← hsum, hc] at hle
    have hX : w ((x : ℚ) * pNum) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hx1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (finite_place_int_cast_le_one2                     w _))
    have hY : w ((y : ℚ) * qNum) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hy1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (finite_place_int_cast_le_one2                     w _))
    have hBase4 : w ((x : ℚ) * pNum) = 1 ∨ w ((y : ℚ)  * qNum) = 1 := by
      by_contra! h
      have := max_lt (lt_of_le_of_ne hX h.1) (lt_of_le_of_ne hY h.2)
      linarith
    rcases hBase4 with h | h
    · obtain ⟨hxu, hAevalZero15⟩ := place_factors_eq_one_of_mul_eq_one                     w h
      by_cases hY2 : w (y : ℚ) = 1
      · refine ⟨1, fun _ => hY2, ?_⟩
        show w (R : ℚ) ≤ w (-(pNum : ℚ) / y)
        rw [neg_div, map_neg_eq_map, map_div₀, hAevalZero15,    hY2, div_one]
        exact hR1
      · have hy' := place_add_one_eq_one_of_ne_one w hY2
        refine ⟨3, fun _ => by simpa using hy', ?_⟩
        show w (R : ℚ) ≤ w (-(pNum : ℚ) / (y + 1))
        rw [neg_div, map_neg_eq_map, map_div₀, hAevalZero15,    hy', div_one]
        exact hR1
    · obtain ⟨hY2, hImageY⟩ := place_factors_eq_one_of_mul_eq_one                 w h
      by_cases hxu : w (x : ℚ) = 1
      · refine ⟨0, fun _ => hxu, ?_⟩
        show w (R : ℚ) ≤ w ((qNum : ℚ) / x)
        rw [map_div₀, hImageY, hxu, div_one]
        exact hR1
      · have hx' := place_add_one_eq_one_of_ne_one w hxu
        refine ⟨2, fun _ => by simpa using hx', ?_⟩
        show w (R : ℚ) ≤ w ((qNum : ℚ) / (x + 1))
        rw [map_div₀, hImageY, hx', div_one]
        exact hR1
  · have key := place_le_max_of_common_divisor_dvd w hDivEq2
    by_cases hxy : w (pNum : ℚ) ≤ w (qNum : ℚ)
    · refine ⟨0, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w ((qNum : ℚ) / x)
      rw [map_div₀]
      exact (key.trans (max_le hxy le_rfl)).trans (le_div_self (apply_nonneg w _) hxw hx1)
    · refine ⟨1, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w (-(pNum : ℚ) / y)
      rw [neg_div, map_neg_eq_map, map_div₀]
      exact (key.trans (max_le le_rfl (le_of_not_ge hxy))).trans (le_div_self (apply_nonneg w _) hyw hy1)

private lemma exists_index_archimedean_log_bound {n : ℕ} (hn : 1 ≤ n) {x y pNum qNum : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hPartial : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(pNum : ℝ)| |(qNum : ℝ)|) :
    ∃ i : Fin 4, ![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] i ≠ 0 ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B ≤
      Real.log |(((![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] i : ℚ)) : ℝ)| := by
  have hxa : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  have hya : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
  have hxM : |(x : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_left _ _
  have hyAux4 : |(y : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := hxa.trans hxM
  have hMBound : (0 : ℝ) < max |(x : ℝ)| |(y : ℝ)| := zero_lt_one.trans_le hM1
  have hGNonneg : (0 : ℝ) ≤ max |(pNum : ℝ)| |(qNum : ℝ)| := le_max_of_le_left (abs_nonneg _)
  have hLeG : 0 < B * max |(pNum : ℝ)| |(qNum : ℝ)| := zero_lt_one.trans_le ((one_le_pow₀ hM1).trans hPartial)
  have hG : (0 : ℝ) < max |(pNum : ℝ)| |(qNum : ℝ)| := by
    rcases hGNonneg.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hLeG; exact absurd hLeG (lt_irrefl 0)
  have hB : 0 < B := by
    by_contra! h
    nlinarith
  have hlog : ((n : ℝ) - 1) * Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
      Real.log B + Real.log (max |(pNum : ℝ)| |(qNum : ℝ)|) := by
    have h := Real.log_le_log (pow_pos hMBound _) hPartial
    rw [Real.log_pow, Real.log_mul hB.ne' hG.ne', Nat.cast_sub hn, Nat.cast_one] at h
    exact h
  have main : ∀ t : ℝ, max |(pNum : ℝ)| |(qNum : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ t →
      ((n : ℝ) - 2) * Real.log (max |(x : ℝ)| |(y : ℝ)|) - Real.log B ≤ Real.log t := by
    intro t ht
    have h1 := Real.log_le_log (div_pos hG hMBound) ht
    rw [Real.log_div hG.ne' hMBound.ne'] at h1
    linarith
  by_cases h : |(pNum : ℝ)| ≤ |(qNum : ℝ)|
  · have hq : max |(pNum : ℝ)| |(qNum : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |(((qNum : ℚ) / x : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, max_eq_right h]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hxa) hxM
    refine ⟨0, ?_, main _ hq⟩
    show (qNum : ℚ) / x ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG hMBound))
  · have hq : max |(pNum : ℝ)| |(qNum : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |((-(pNum : ℚ) / y : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, abs_neg, max_eq_left (le_of_not_ge h)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hya) hyAux4
    refine ⟨1, ?_, main _ hq⟩
    show -(pNum : ℚ) / y ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG hMBound))

theorem log_abs_le_normalized_place_sum {n : ℕ} (hn : 1 ≤ n) {x y pNum qNum c R : ℤ} {B : ℝ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hR : R ≠ 0) (hEuler : x * pNum + y * qNum = c) (hDivEq2 : ∀ q : ℤ, q ∣ pNum → q ∣ qNum → q ∣ R)
    (hPartial : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(pNum : ℝ)| |(qNum : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ v, ![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] (a v) ≠ 0) ∧
      (∀ w, ![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] (b w) ≠ 0) ∧
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        normalizedPlaceLogSum (fun v => ![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] (a v))
          (fun w => ![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] (b w)) := by
  classical
  obtain ⟨i₀, hiZeroMem2, hi₀⟩ := exists_index_archimedean_log_bound hn hx hy hPartial
  choose b hb using fun w : FinitePlace ℚ => exists_index_finite_place_log_bound w hx hy hR hEuler hDivEq2
  refine ⟨fun _ => i₀, b, fun _ => hiZeroMem2, fun w => (hb w).1, fun w hw => (hb w).2.1 hw, ?_⟩
  have hMapEvalEq : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  have hLogBound3 : ∑ᶠ w : FinitePlace ℚ, Real.log (w (R : ℚ)) = -Real.log |(R : ℝ)| := by
    rw [← Real.log_finprod (fun w => FinitePlace.pos_iff.2 hMapEvalEq), FinitePlace.prod_eq_inv_abs_norm hMapEvalEq,
      Algebra.norm_self, MonoidHom.id_apply]
    push_cast
    rw [Real.log_inv]
  have hfin : -Real.log |(R : ℝ)| ≤ ∑ᶠ w : FinitePlace ℚ,
      Real.log (w (![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] (b w))) := by
    rw [← hLogBound3]
    refine finsum_le_finsum ?_ ?_ fun w => (hb w).2.2
    · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hMapEvalEq) fun w hw => ?_
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      exact fun h => hw (by rw [h, Real.log_one])
    · have hS : ∀ i : Fin 4, (Function.support fun w : FinitePlace ℚ =>
          Real.log (w (![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] i))).Finite := by
        intro i
        by_cases h0 : ![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] i = 0
        · simp [h0]
        · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
          simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
          exact fun h => hw (by rw [h, Real.log_one])
      exact (Set.finite_iUnion hS).subset fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have hMult : (default : InfinitePlace ℚ).mult = 1 := by
    exact InfinitePlace.mult_isReal ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  rw [normalizedPlaceLogSum, Fintype.sum_unique, hMult, Module.finrank_self, Nat.cast_one, one_mul, div_one,
    Rat.infinitePlace_apply]
  dsimp only
  rw [Rat.cast_abs]
  linarith

theorem height_lower_bound_via_place_sum {n : ℕ} (hn : 1 ≤ n) {x y pNum qNum c R : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (hEuler : x * pNum + y * qNum = c) (hDivEq2 : ∀ q : ℤ, q ∣ pNum → q ∣ qNum → q ∣ R)
    (hPartial : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(pNum : ℝ)| |(qNum : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        normalizedPlaceLogSum (fun v => ![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] (a v))
          (fun w => ![(qNum : ℚ) / x, -pNum / y, qNum / (x + 1), -pNum / (y + 1)] (b w)) := by
  obtain ⟨a, b, -, -, h⟩ := log_abs_le_normalized_place_sum hn hx hy hR hEuler hDivEq2 hPartial
  exact ⟨a, b, h⟩
end ArithmeticResults.Integral
