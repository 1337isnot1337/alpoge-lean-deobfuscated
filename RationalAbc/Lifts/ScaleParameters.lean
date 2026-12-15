import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale parameters for the lift family

Arithmetic from Alpöge–Anonymous–Claude, project 11, `P.M19989` and
`P.M74233`. The geometric hypotheses and induction are in `P.M54950`.

The size induction uses three scales. The parameter `t` controls the error,
`lam` bounds the number of summands, and `J` controls the final size.

The inequality `t ^ 20 ≤ lam` needs a separate exponent hypothesis.
The order assumptions `10 ^ 6 ≤ t ≤ lam ≤ J` alone do not imply it.
In `P.M74233`, line 21 supplies this hypothesis through the scale conditions
and the exponent bound from `P.M54950`, line 90.

All estimates below concern real numbers and natural-number counts.
They require no geometric constructions or additional cone instances.
-/

noncomputable section

namespace RationalAbcReading.Lifts

section StepDecay

-- Project 11 · P.M54950 · lines 27–27
-- Project 11 · P.M19989 · lines 11–19
/-- The decay factor lies between two consecutive inverse powers.

For `t ≥ 1`, the square root lies between `1` and `t`. Division by
`√t` therefore removes at most one additional power of `t`. These two
bounds let the induction compare errors with integral powers of `t`. -/
theorem stepDecay_bounds {t : ℝ} (ht : 1 ≤ t) :
    t⁻¹ ^ 6 ≤ t⁻¹ ^ 5 / √t ∧
    t⁻¹ ^ 5 / √t ≤ t⁻¹ ^ 5 := by
  have ht₀ : 0 < t := by linarith
  have hs : √t ≤ t :=
    Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 ht₀
  constructor
  · calc
      t⁻¹ ^ 6 = t⁻¹ ^ 5 * t⁻¹ := by ring
      _ ≤ t⁻¹ ^ 5 * (√t)⁻¹ :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hs₀ hs
          |> fun h => by simpa only [one_div] using h) (by positivity)
      _ = t⁻¹ ^ 5 / √t := by rw [div_eq_mul_inv]
  · exact div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

-- Project 11 · P.M19989 · lines 67–74
/-- At scale `16` or larger, the fifth inverse power is at most `1 / 16`.
This gives a uniform upper bound for the error at each induction step. -/
theorem inverse_fifth_le_one_div_sixteen {t : ℝ} (ht : 16 ≤ t) :
    t⁻¹ ^ 5 ≤ 1 / 16 := by
  have ht₀ : 0 < t := by linarith
  have hi : t⁻¹ ≤ 1 / 16 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ht
  have hi₁ : t⁻¹ ≤ 1 := by linarith
  calc
    t⁻¹ ^ 5 ≤ t⁻¹ :=
      pow_le_of_le_one (by positivity) hi₁ (by norm_num)
    _ ≤ 1 / 16 := hi

-- Project 11 · P.M19989 · lines 67–74
/-- The induction can absorb an auxiliary error bounded by one eighth
of `t⁻¹ ^ 6`. The lower decay bound absorbs this error, while the upper
bound keeps the decay factor below `1 / 16`. -/
theorem stepDecay_error_bounds {t δ : ℝ} (ht : 16 ≤ t)
    (hδ : 8 * δ ≤ t⁻¹ ^ 6) :
    8 * δ ≤ t⁻¹ ^ 5 / √t ∧
    t⁻¹ ^ 5 / √t ≤ 1 / 16 := by
  obtain ⟨hlo, hhi⟩ := stepDecay_bounds (t := t) (by linarith)
  exact ⟨hδ.trans hlo, hhi.trans (inverse_fifth_le_one_div_sixteen ht)⟩

-- Project 11 · P.M54950 · lines 78–81
-- Project 11 · P.M54950 · lines 125–135
/-- The eighth inverse power fits inside one third of the decay factor.
This numerical comparison links the normalized sum to the final error
budget. The intermediate geometric estimate has coefficient `7 / 2`. -/
theorem stepDecay_residual_bound {t : ℝ} (ht : 16 ≤ t) :
    3 * (t⁻¹ ^ 5 / √t + t⁻¹ ^ 8) ≤
      4 * (t⁻¹ ^ 5 / √t) := by
  have ht₀ : 0 < t := by linarith
  have hi₀ : 0 < t⁻¹ := by positivity
  have hi : t⁻¹ ≤ 1 / 16 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ht
  have hi₂ : 3 * t⁻¹ ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ hi₀.le hi 2
    nlinarith
  have hres : 3 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 := by
    calc
      3 * t⁻¹ ^ 8 = (3 * t⁻¹ ^ 2) * t⁻¹ ^ 6 := by ring
      _ ≤ 1 * t⁻¹ ^ 6 :=
        mul_le_mul_of_nonneg_right hi₂ (by positivity)
      _ = t⁻¹ ^ 6 := one_mul _
  have hlo := (stepDecay_bounds (t := t) (by linarith)).1
  linarith

end StepDecay

section PrimeScale

-- Project 11 · P.M74233 · lines 14–18
/-- A tenth power dominates twice its base once the base reaches `2`.
This converts the lower bound on the prime into the separation bound
needed throughout the induction up to size `2 * J`. -/
theorem two_mul_le_tenth_pow {J : ℝ} (hJ : 2 ≤ J) :
    2 * J ≤ J ^ 10 := by
  have hJ₀ : 0 ≤ J := by linarith
  have hJ₁ : 1 ≤ J := by linarith
  have hJ₉ : J ≤ J ^ 9 := le_self_pow₀ hJ₁ (by norm_num)
  calc
    2 * J ≤ J ^ 9 * J :=
      mul_le_mul_of_nonneg_right (hJ.trans hJ₉) hJ₀
    _ = J ^ 10 := by ring

-- Project 11 · P.M74233 · lines 10–24
-- Project 11 · P.M54950 · lines 29–34
/-- The width `t⁻¹ ^ 2` is positive and its square is strictly below
`1 / 4`. The large lower bound on `t` gives a strict margin, which
allows later estimates to divide by positive width-dependent factors. -/
theorem scale_width_bounds {t : ℝ} (ht : (10 : ℝ) ^ 6 ≤ t) :
    0 < t⁻¹ ^ 2 ∧ (t⁻¹ ^ 2) ^ 2 < 1 / 4 := by
  have ht₀ : 0 < t := by linarith
  have ht₃ : 3 ≤ t := by linarith
  have hi₀ : 0 < t⁻¹ := by positivity
  have hi : t⁻¹ ≤ 1 / 3 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ht₃
  have hi₂ : t⁻¹ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hi₀.le hi 2
  have hi₄ : (t⁻¹ ^ 2) ^ 2 ≤ ((1 / 3 : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hi₂ 2
  refine ⟨by positivity, hi₄.trans_lt ?_⟩
  norm_num

-- Project 11 · P.M74233 · lines 8–24
-- Project 11 · P.M54950 · lines 29–34
-- Project 11 · P.M54950 · lines 88–94
/-- Assemble the prime and width bounds for a scale with exponent `a`.

The order assumptions place `J` above `10 ^ 6`. Its tenth power then
dominates both `7` and `2 * J`. The exponent assumption supplies the
independent lower bound on `lam` because powers of `t ≥ 1` increase
with their exponent.

The prime is a natural number, as in the source. The separation bound
uses its real coercion. The argument needs only its size. -/
theorem prime_scale_bounds {t lam J : ℝ} {p a : ℕ}
    (ht : (10 : ℝ) ^ 6 ≤ t)
    (htlam : t ≤ lam)
    (hlamJ : lam ≤ J)
    (hp : J ^ 10 ≤ (p : ℝ))
    (ha : 20 ≤ a)
    (hpow : t ^ a ≤ lam) :
    7 ≤ p ∧
    2 * J ≤ (p : ℝ) ∧
    0 < t⁻¹ ^ 2 ∧
    (t⁻¹ ^ 2) ^ 2 < 1 / 4 ∧
    t ^ 20 ≤ lam := by
  have ht₁ : 1 ≤ t := by linarith
  have hJ : 2 ≤ J := by linarith
  have hsep : 2 * J ≤ (p : ℝ) :=
    (two_mul_le_tenth_pow hJ).trans hp
  have hp₇ : (7 : ℝ) ≤ (p : ℝ) := by linarith
  have hp₇' : 7 ≤ p := by exact_mod_cast hp₇
  obtain ⟨hw₀, hw₂⟩ := scale_width_bounds ht
  have htwenty : t ^ 20 ≤ lam :=
    (pow_le_pow_right₀ ht₁ ha).trans hpow
  exact ⟨hp₇', hsep, hw₀, hw₂, htwenty⟩

end PrimeScale

section ScaleRatios

-- Project 11 · P.M54950 · lines 21–23
-- Project 11 · P.M19989 · lines 47–55
/-- The ceiling adds less than one to `t ^ 7`. Two further summands
therefore fit below `t ^ 8` when `t ≥ 4`. The exponent margin up to
`20` places the entire family below `lam`. -/
theorem scale_count_le_lam {t lam : ℝ} (ht : 4 ≤ t)
    (hpow : t ^ 20 ≤ lam) :
    ((⌈t ^ 7⌉₊ + 2 : ℕ) : ℝ) ≤ lam := by
  have ht₀ : 0 ≤ t := by linarith
  have ht₁ : 1 ≤ t := by linarith
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ t ^ 7 by positivity)
  have hseven : 1 ≤ t ^ 7 := one_le_pow₀ ht₁
  have hmargin : t ^ 7 + 3 ≤ t ^ 8 := by
    have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ t ^ 7 by positivity)
    have h8 : t ^ 7 * t = t ^ 8 := by ring
    linarith
  have hpowers : t ^ 8 ≤ t ^ 20 :=
    pow_le_pow_right₀ ht₁ (by norm_num)
  push_cast
  linarith

-- Project 11 · P.M54950 · lines 21–23
-- Project 11 · P.M54950 · lines 98–102
/-- Two full weights and `k` half weights have total weight
`2 + k / 2`. The ratio of the number of summands to this weight is
between `1` and `2`. Normalization therefore increases a uniform
per-summand error by a factor of at most `2`. -/
theorem scale_count_ratio_bounds (k : ℕ) :
    1 ≤ ((k : ℝ) + 2) / (2 + (k : ℝ) / 2) ∧
    ((k : ℝ) + 2) / (2 + (k : ℝ) / 2) ≤ 2 := by
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hd : 0 < 2 + (k : ℝ) / 2 := by positivity
  constructor
  · apply (le_div_iff₀ hd).2
    linarith
  · apply (div_le_iff₀ hd).2
    linarith

-- Project 11 · P.M54950 · lines 21–23
-- Project 11 · P.M54950 · lines 98–102
/-- The total weight of the family is at least `t ^ 7 / 2`.
Its reciprocal is therefore at most twice the seventh inverse power.
This estimate controls error terms that occur only once in the sum. -/
theorem scale_inverse_weight_le {t : ℝ} (ht : 0 < t) :
    (2 + (⌈t ^ 7⌉₊ : ℝ) / 2)⁻¹ ≤ 2 * t⁻¹ ^ 7 := by
  have hceil : t ^ 7 ≤ (⌈t ^ 7⌉₊ : ℝ) := Nat.le_ceil _
  have hden : t ^ 7 / 2 ≤ 2 + (⌈t ^ 7⌉₊ : ℝ) / 2 := by
    linarith
  calc
    (2 + (⌈t ^ 7⌉₊ : ℝ) / 2)⁻¹
        ≤ (t ^ 7 / 2)⁻¹ := by
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by positivity) hden
    _ = 2 * t⁻¹ ^ 7 := by
      rw [inv_div, div_eq_mul_inv, inv_pow]

-- Project 11 · P.M54950 · lines 39–41
-- Project 11 · P.M54950 · lines 51–52
/-- Dividing an error of size `3 * lam / t` by `⌈lam⌉₊` leaves an
error of at most `3 / t`. The ceiling can only increase the positive
denominator. -/
theorem scale_ceiling_error_le {t lam : ℝ} (ht : 0 < t)
    (hlam : 0 < lam) :
    (3 * lam / t) / (⌈lam⌉₊ : ℝ) ≤ 3 / t := by
  have hceil : lam ≤ (⌈lam⌉₊ : ℝ) := Nat.le_ceil _
  have hden : 0 < (⌈lam⌉₊ : ℝ) := hlam.trans_le hceil
  apply (div_le_iff₀ hden).2
  calc
    3 * lam / t = (3 / t) * lam := by ring
    _ ≤ (3 / t) * (⌈lam⌉₊ : ℝ) :=
      mul_le_mul_of_nonneg_left hceil (by positivity)

-- Project 11 · P.M54950 · lines 83–86
/-- The square-root correction is small at the initial scale.
The lower bound `√t ≥ 1000` gives a uniform upper bound for the
multiplicative factor in the sum-defect estimate. -/
theorem scale_sqrt_ratio_bounds {t : ℝ} (ht : (10 : ℝ) ^ 6 ≤ t) :
    0 < 3 / √t ∧ 1 + 3 / √t ≤ 1 + 3 / 1000 := by
  have ht₀ : 0 < t := by linarith
  have hs : (1000 : ℝ) ≤ √t := by
    apply (Real.le_sqrt (by norm_num) ht₀.le).2
    linarith
  have hs₀ : 0 < √t := Real.sqrt_pos.2 ht₀
  have hdiv : (3 : ℝ) / √t ≤ 3 / 1000 :=
    div_le_div_of_nonneg_left
      (by norm_num : (0 : ℝ) ≤ 3)
      (by norm_num : (0 : ℝ) < 1000) hs
  constructor
  · exact div_pos (by norm_num) hs₀
  · exact add_le_add le_rfl hdiv

-- Project 11 · P.M19989 · lines 75–88
-- Project 11 · P.M19989 · lines 37–41
/-- Separation of `lam` and `J` bounds their ratio by `1 / 2`.
Multiplication by `J` then places both `lam * J` and the linear term
`J` inside the quadratic size budget. -/
theorem scale_ratio_bounds {lam J : ℝ} (hJ : 2 ≤ J)
    (hsep : 2 * lam ≤ J) :
    lam / J ≤ 1 / 2 ∧
    lam * J ≤ J ^ 2 / 2 ∧
    J ≤ J ^ 2 / 2 := by
  have hJ₀ : 0 < J := by linarith
  refine ⟨?_, ?_, ?_⟩
  · apply (div_le_iff₀ hJ₀).2
    linarith
  · have h := mul_le_mul_of_nonneg_right hsep hJ₀.le
    nlinarith
  · have h := mul_le_mul_of_nonneg_right hJ hJ₀.le
    nlinarith

-- Project 11 · P.M19989 · lines 38–41
-- Project 11 · P.M19989 · lines 85–88
/-- A twenty-first-power scale separation already implies the factor
of two needed for the quadratic size estimates. This is an alternative
to the direct factor-of-two estimate used at P.M19989, lines 37 and 85. -/
theorem scale_ratio_bounds_of_pow {lam J : ℝ} (hlam : 2 ≤ lam)
    (hpow : lam ^ 21 ≤ J) :
    2 * lam ≤ J ∧
    lam / J ≤ 1 / 2 ∧
    lam * J ≤ J ^ 2 / 2 ∧
    J ≤ J ^ 2 / 2 := by
  have hlam₀ : 0 ≤ lam := by linarith
  have hlam₁ : 1 ≤ lam := by linarith
  have hsq : 2 * lam ≤ lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hlam hlam₀]
  have hsep : 2 * lam ≤ J :=
    hsq.trans ((pow_le_pow_right₀ hlam₁ (by norm_num : 2 ≤ 21)).trans hpow)
  have hJ : 2 ≤ J := by linarith
  exact ⟨hsep, scale_ratio_bounds hJ hsep⟩

end ScaleRatios

end RationalAbcReading.Lifts
