import Mathlib.Analysis.SpecificLimits.Basic
import RationalAbc.Weights.Basic

/-!
# Geometric sums in independent coordinates

P.M60500 splits off the first coordinate and factors a sum over all
exponent vectors into one geometric series per coordinate. The selected
lemmas from Q.M15210 compare factors with different exponents. For
0 ≤ x < 1 the average of the first k powers of x decreases with k.
Consequently k / (1 − xᵏ) increases. This will bound the cost of
shifting the level weights by one in the tail estimate.
-/

open scoped ENNReal

namespace RationalAbcReading.WeightedCount

-- Project 11 · P.M60500 · lines 7–30
theorem weightBase_lt_one {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) : weightBase p m T < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

-- Write an exponent vector as a first entry a followed by a vector β.
theorem tsum_fin_cons {n : ℕ} (F : (Fin (n + 1) → ℕ) → ℝ≥0∞) :
    ∑' α, F α = ∑' β : Fin n → ℕ, ∑' a : ℕ, F (Fin.cons a β) := by
  rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, ENNReal.tsum_prod']
  exact ENNReal.tsum_comm

theorem tsum_prod_coordinates (n : ℕ) (f : Fin n → ℕ → ℝ≥0∞) :
    ∑' a : Fin n → ℕ, ∏ v, f v (a v) = ∏ v, ∑' k, f v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tsum_fin_cons]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ih (fun j => f j.succ)]

-- The extended-real identity also holds if a geometric series diverges.
theorem tsum_weight_eq_prod {n : ℕ} (y : ℝ≥0∞) (c : Fin n → ℕ) :
    ∑' β : Fin n → ℕ, y ^ (∑ j, c j * β j) = ∏ j, (1 - y ^ c j)⁻¹ := by
  simp_rw [← Finset.prod_pow_eq_pow_sum, pow_mul]
  rw [tsum_prod_coordinates n fun j k => (y ^ c j) ^ k]
  simp_rw [ENNReal.tsum_geometric]

-- Project 11 · Q.M15210 · lines 23–28
-- Every one of the first β terms is at least t^β.
theorem last_power_le_geometric_sum (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (β : ℕ) :
    (β : ℝ) * t ^ β ≤ ∑ i ∈ Finset.range β, t ^ i := by
  have : ∀ i ∈ Finset.range β, t ^ β ≤ t ^ i := fun i hi =>
    pow_le_pow_of_le_one h0 h1 (Finset.mem_range.1 hi).le
  have h := Finset.card_nsmul_le_sum _ _ _ this
  simpa [nsmul_eq_mul] using h

-- Project 11 · Q.M15210 · lines 36–54
-- Compare the averages without dividing, so β = 0 is allowed.
theorem geometric_sum_average_antitone (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) {α β : ℕ} (h : β ≤ α) :
    (β : ℝ) * ∑ i ∈ Finset.range α, t ^ i ≤ α * ∑ i ∈ Finset.range β, t ^ i := by
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have hI : ∑ i ∈ Finset.Ico β α, t ^ i ≤ ((α : ℝ) - β) * t ^ β := by
    have : ∀ i ∈ Finset.Ico β α, t ^ i ≤ t ^ β := fun i hi =>
      pow_le_pow_of_le_one h0 h1 (Finset.mem_Ico.1 hi).1
    have h2 := Finset.sum_le_card_nsmul _ _ _ this
    simpa [nsmul_eq_mul, Nat.cast_sub h] using h2
  have hg := last_power_le_geometric_sum t h0 h1 β
  have hb : (0 : ℝ) ≤ β := Nat.cast_nonneg _
  have hab : (β : ℝ) ≤ α := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_left hI hb, mul_le_mul_of_nonneg_left hg (sub_nonneg.2 hab)]

-- Multiply the geometric sums by 1 − t.
theorem one_sub_pow_comparison (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) {α β : ℕ} (h : β ≤ α) :
    (β : ℝ) * (1 - t ^ α) ≤ α * (1 - t ^ β) := by
  rw [← mul_neg_geom_sum, ← mul_neg_geom_sum]
  have := geometric_sum_average_antitone t h0 h1 h
  have h2 : 0 ≤ 1 - t := by linarith
  nlinarith [mul_le_mul_of_nonneg_left this h2]

-- Project 11 · Q.M15210 · lines 67–75
theorem inv_one_sub_pow_eq_ofReal {x : ℝ≥0∞} (hx : x < 1) {k : ℕ} (hk : 0 < k) :
    (1 - x ^ k)⁻¹ = ENNReal.ofReal ((1 - x.toReal ^ k)⁻¹) := by
  have hxt : x ≠ ⊤ := (hx.trans ENNReal.one_lt_top).ne
  have hxNonneg : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have hxReal : x.toReal < 1 := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).2 hx
  have hp : x.toReal ^ k < 1 := pow_lt_one₀ hxNonneg hxReal hk.ne'
  rw [ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_pow hxNonneg, ENNReal.ofReal_toReal hxt]

-- Project 11 · Q.M15210 · lines 81–83
theorem toReal_lt_one {x : ℝ≥0∞} (hx : x < 1) : x.toReal < 1 := by
  have hxt : x ≠ ⊤ := (hx.trans ENNReal.one_lt_top).ne
  rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).2 hx

-- Project 11 · Q.M15210 · lines 109–121
-- Both denominators are positive, so we may cross-multiply in ℝ.
theorem scaled_inv_one_sub_pow_mono {x : ℝ≥0∞} (hx : x < 1) {α β : ℕ} (hβ : 0 < β) (h : β ≤ α) :
    (β : ℝ≥0∞) * (1 - x ^ β)⁻¹ ≤ α * (1 - x ^ α)⁻¹ := by
  have hxNonneg : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have hxReal := toReal_lt_one hx
  rw [inv_one_sub_pow_eq_ofReal hx hβ, inv_one_sub_pow_eq_ofReal hx (lt_of_lt_of_le hβ h), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast (α : ℕ), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 0 < 1 - x.toReal ^ β := by have := pow_lt_one₀ hxNonneg hxReal hβ.ne'; linarith
  have ha : 0 < 1 - x.toReal ^ α := by
    have := pow_lt_one₀ hxNonneg hxReal (lt_of_lt_of_le hβ h).ne'; linarith
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hb ha]
  exact one_sub_pow_comparison _ hxNonneg hxReal.le h

end RationalAbcReading.WeightedCount
