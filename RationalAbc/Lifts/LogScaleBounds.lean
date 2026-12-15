import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Logarithmic widths and lift scale bounds

Reading edition of Alpöge–Anonymous–Claude, MIT Project 11, `P.M82248` and `P.M54950`.

## Source map

* `P.M82248`, lines 9–20 — asymmetric logarithmic width increment bound (`w470457`).
* `P.M82248`, lines 22–24 — asymmetric logarithmic width upper bound (`w433810`).
* `P.M82248`, lines 29–38 — cubic and linear scale lower bounds.
* `P.M54950`, lines 15–19 — size-induction threshold hypotheses (`v533259`).
* `P.M54950`, lines 29–34 — numerical lift scale hypotheses.

The asymmetric width `projectLogWidth η = log ((1 + η / 2) / (1 - η / 4))`
matches the denominator `1 - η / 4` used in `P.M82248`, lines 11–18, and
satisfies `projectLogWidth η' - projectLogWidth η ≤ η' - η` on `[0, 1]`.
For contrast, the symmetric width `logWidth η = log ((1 + η / 2) / (1 - η / 2))`
satisfies the reverse inequality `η ≤ logWidth η` (strictly for `0 < η ≤ 1`).
-/

noncomputable section

namespace RationalAbcReading.Lifts

section ProjectWidth

-- Project 11/P/M82248.lean:11-18
/-- The asymmetric logarithmic width reconstructed from the source proof. -/
def projectLogWidth (η : ℝ) : ℝ :=
  Real.log ((1 + η / 2) / (1 - η / 4))

-- Project 11/P/M82248.lean:9-20
/-- The asymmetric width increases by at most the change in its argument. -/
theorem projectLogWidth_sub_le {η η' : ℝ}
    (h0 : 0 ≤ η) (hle : η ≤ η') (h1 : η' ≤ 1) :
    projectLogWidth η' - projectLogWidth η ≤ η' - η := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 4 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 4 := by linarith
  unfold projectLogWidth
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos
    (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) h0)
    (by linarith : (0 : ℝ) ≤ 4 - η'),
    mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr h1)]

-- Project 11/P/M82248.lean:22-24
/-- The asymmetric width is at most its argument on the unit interval. -/
theorem projectLogWidth_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    projectLogWidth η ≤ η := by
  simpa [projectLogWidth] using projectLogWidth_sub_le le_rfl h0 h1

-- Project 11/P/M82248.lean:11-18
/-- The asymmetric width is nonnegative on the unit interval. -/
theorem projectLogWidth_nonneg {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    0 ≤ projectLogWidth η := by
  unfold projectLogWidth
  apply Real.log_nonneg
  rw [le_div_iff₀ (by linarith : 0 < 1 - η / 4)]
  linarith

-- Project 11/P/M82248.lean:9-24
/-- Both bounds for the reconstructed source width. -/
theorem projectLogWidth_bounds {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    0 ≤ projectLogWidth η ∧ projectLogWidth η ≤ η :=
  ⟨projectLogWidth_nonneg h0 h1, projectLogWidth_le h0 h1⟩

end ProjectWidth

section SymmetricWidth

-- Project 11/P/M82248.lean:9-20 (symmetric variant)
/-- The symmetric logarithmic width specified for the lift interface. -/
def logWidth (η : ℝ) : ℝ :=
  Real.log ((1 + η / 2) / (1 - η / 2))

-- Project 11/P/M82248.lean:22-24 (symmetric variant)
@[simp]
theorem logWidth_zero : logWidth 0 = 0 := by
  simp [logWidth]

-- Project 11/P/M82248.lean:9-20 (symmetric variant)
/-- The exact rational upper bound obtained from `log x ≤ x - 1`. -/
theorem logWidth_sub_le {η η' : ℝ}
    (h0 : 0 ≤ η) (hle : η ≤ η') (h1 : η' ≤ 1) :
    logWidth η' - logWidth η ≤
      (η' - η) / ((1 - η' / 2) * (1 + η / 2)) := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 2 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 2 := by linarith
  have hD := mul_pos hB' hA
  unfold logWidth
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos
    (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq]
  apply le_of_eq
  rw [sub_eq_iff_eq_add, div_eq_iff hD.ne',
    add_mul _ (1 : ℝ) ((1 - η' / 2) * (1 + η / 2)),
    div_mul_cancel₀ _ hD.ne']; ring

-- Project 11/P/M82248.lean:22-24 (symmetric variant)
/-- The symmetric width has a rational upper bound. -/
theorem logWidth_le_div {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    logWidth η ≤ η / (1 - η / 2) := by
  simpa using logWidth_sub_le le_rfl h0 h1

-- Project 11/P/M82248.lean:9-20 (symmetric variant)
/-- A quadratic error bound from the reciprocal logarithm. -/
private theorem logWidth_lower_error {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    η - logWidth η ≤ η ^ 2 := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 2 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hB hA)
  rw [Real.log_div hB.ne' hA.ne'] at h
  have hq : (1 - η / 2) / (1 + η / 2) ≤ 1 - η + η ^ 2 := by
    rw [div_le_iff₀ hA]
    nlinarith [sq_nonneg η, pow_nonneg h0 3]
  unfold logWidth
  rw [Real.log_div hA.ne' hB.ne']
  linarith

-- Project 11/P/M82248.lean:9-20 (symmetric variant)
/-- Halving a positive argument more than halves its symmetric width. -/
private theorem twice_logWidth_half_lt {η : ℝ}
    (h0 : 0 < η) (h1 : η ≤ 1) :
    2 * logWidth (η / 2) < logWidth η := by
  have hA : 0 < 1 + η / 2 / 2 := by linarith
  have hB : 0 < 1 - η / 2 / 2 := by linarith
  have hD : 0 < 1 - η / 2 := by linarith
  have hr :
      ((1 + η / 2 / 2) / (1 - η / 2 / 2)) ^ 2 <
        (1 + η / 2) / (1 - η / 2) := by
    rw [div_pow, div_lt_div_iff₀ (pow_pos hB 2) hD]
    nlinarith [pow_pos h0 3]
  have hh := Real.log_lt_log (pow_pos (div_pos hA hB) 2) hr
  rw [Real.log_pow] at hh
  norm_num at hh
  exact hh

-- Project 11/P/M82248.lean:9-20 (symmetric variant)
/-- Repeated halving makes the quadratic error arbitrarily small. -/
private theorem logWidth_lower_aux (n : ℕ) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ((n : ℝ) + 1) * (η - logWidth η) ≤ η ^ 2 := by
  induction n generalizing η with
  | zero =>
    simpa using logWidth_lower_error h0 h1
  | succ n ih =>
    rcases h0.eq_or_lt with he | hp
    · subst η
      simp
    have hh := ih (η := η / 2) (by linarith) (by linarith)
    have hs := twice_logWidth_half_lt hp h1
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have he := logWidth_lower_error
      (η := η / 2) (by linarith) (by linarith)
    rw [Nat.cast_succ]
    calc
      ((n : ℝ) + 1 + 1) * (η - logWidth η)
          ≤ ((n : ℝ) + 1 + 1) * (η - 2 * logWidth (η / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ η ^ 2 := by nlinarith only [hh, he]

-- Project 11/P/M82248.lean:9-24 (symmetric variant)
/-- The symmetric logarithmic width dominates its argument. -/
theorem le_logWidth {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    η ≤ logWidth η := by
  by_contra h
  have hd : 0 < η - logWidth η := sub_pos.mpr (lt_of_not_ge h)
  obtain ⟨n, hn⟩ := exists_nat_gt (η ^ 2 / (η - logWidth η))
  rw [div_lt_iff₀ hd] at hn
  nlinarith [logWidth_lower_aux n h0 h1]

-- Project 11/P/M82248.lean:9-24 (symmetric variant)
/-- The symmetric width is nonnegative on the unit interval. -/
theorem logWidth_nonneg {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    0 ≤ logWidth η :=
  h0.trans (le_logWidth h0 h1)

-- Project 11/P/M82248.lean:9-24 (symmetric variant)
/-- Strict inequality rules out the asymmetric upper bound here. -/
theorem lt_logWidth {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    η < logWidth η := by
  have hh := le_logWidth (η := η / 2) (by linarith) (by linarith)
  linarith [twice_logWidth_half_lt h0 h1]

-- Project 11/P/M82248.lean:9-24 (symmetric variant)
/-- A linear upper bound valid for the symmetric width. -/
theorem logWidth_le_two_mul {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    logWidth η ≤ 2 * η := by
  refine (logWidth_le_div h0 h1).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - η / 2)]
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

end SymmetricWidth

section ScaleBounds

-- Project 11/P/M82248.lean:29-38
-- Project 11/P/M54950.lean:17-18
/-- Remove the cubic factor from the lower bound on the scale. -/
theorem million_le_of_size {c t : ℝ} (hc : 0 ≤ c)
    (ht : 10 ^ 6 * (c + 1) ^ 3 ≤ t) :
    10 ^ 6 ≤ t := by
  have hp : (1 : ℝ) ≤ (c + 1) ^ 3 :=
    one_le_pow₀ (by linarith : (1 : ℝ) ≤ c + 1)
  linarith

-- Project 11/P/M54950.lean:29-34
/-- The million-scale hypothesis implies the smaller numerical threshold. -/
theorem sixteen_le_of_million_le {t : ℝ} (ht : 10 ^ 6 ≤ t) :
    16 ≤ t :=
  le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 6) ht

-- Project 11/P/M54950.lean:15-19
-- Project 11/P/M54950.lean:29-34
/-- Reduce the construction exponent to the lift exponent. -/
theorem pow_twenty_le_of_size {t J : ℝ} {g : ℕ}
    (ht : 1 ≤ t) (hg : 1 ≤ g) (hJ : t ^ (g * 530) ≤ J) :
    t ^ 20 ≤ J := by
  have he : 20 ≤ g * 530 := by
    calc
      20 ≤ 1 * 530 := by norm_num
      _ ≤ g * 530 := Nat.mul_le_mul_right 530 hg
  exact (pow_le_pow_right₀ ht he).trans hJ

-- Project 11/P/M54950.lean:15-19
-- Project 11/P/M54950.lean:29-34
/-- The three numerical scale bounds require only the first two size
hypotheses and positivity of the construction exponent. -/
theorem liftScaleBounds_of_size {c t J : ℝ} {g : ℕ}
    (hc : 0 ≤ c) (hg : 1 ≤ g)
    (ht : 10 ^ 6 * (c + 1) ^ 3 ≤ t)
    (hJ : t ^ (g * 530) ≤ J) :
    10 ^ 6 ≤ t ∧ 16 ≤ t ∧ t ^ 20 ≤ J := by
  have hm := million_le_of_size hc ht
  have hs := sixteen_le_of_million_le hm
  exact ⟨hm, hs, pow_twenty_le_of_size (by linarith) hg hJ⟩

-- Project 11/P/M54950.lean:15-19
-- Project 11/P/M54950.lean:29-34
/-- Specialize the bridge to the source exponent `84 * n + 94 + c`.
The logarithmic budget remains available for subsequent lift estimates. -/
theorem liftScaleBounds_of_sizeConstruction {n c : ℕ} {t J : ℝ}
    (_hn : 0 < n)
    (ht : 10 ^ 6 * ((c : ℝ) + 1) ^ 3 ≤ t)
    (hJ : t ^ ((84 * n + 94 + c) * 530) ≤ J)
    (_hlog : 5 * (2 * Real.log J + 4) ^ n ≤ Real.sqrt t) :
    10 ^ 6 ≤ t ∧ 16 ≤ t ∧ t ^ 20 ≤ J := by
  have hg : 1 ≤ 84 * n + 94 + c := by
    have h : 1 ≤ 84 * n + 94 :=
      le_trans (by norm_num : 1 ≤ 94) (Nat.le_add_left 94 (84 * n))
    exact h.trans (Nat.le_add_right _ _)
  exact liftScaleBounds_of_size (Nat.cast_nonneg c) hg ht hJ

end ScaleBounds

end RationalAbcReading.Lifts

end
