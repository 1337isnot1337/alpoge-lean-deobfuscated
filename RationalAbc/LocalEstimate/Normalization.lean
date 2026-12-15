import RationalAbc.LocalEstimate.Scale

/-!
# Normalizing both relative length estimates

Write e = 1/E, A = na, ε = e/(2b) and N = ε/A. The explicit height
bound makes F at least 5b and gives 1 ≤ FN. For k ≥ 1 and σ ≥ (k + 1) F²,
this same F converts an upper error of 5b/σ into at most 1/k.
On the lower side each leaf and the distinguished atom cost 5b/σ.
For at most k leaves the scaled loss is at most one. If the scaled
mass is at least two, at least one unit remains.

These numerical implications do not use the geometry of the cells.
They are extracted from project 11, P.M77216, theorem w081014.
-/

namespace RationalAbcReading.LocalEstimate

variable {b a e F σ : ℝ} {n E k : ℕ}

-- Project 11 · P.M77216 · lines 95–133 · adapted
theorem normalization_parameters (hbOne : 1 ≤ b) (hn1 : (1 : ℝ) ≤ n) (ha3 : 3 ≤ a)
    (hE4 : (4 : ℝ) ≤ E) (he : e = 1 / E) (hheight : 320 * b ^ 3 * n * a * E ^ 2 ≤ F) :
    5 * b ≤ F ∧ n * a ≤ F ∧ e / (2 * b) ≤ 1 ∧ e / (2 * b) / (n * a) ≤ 1 ∧
      1 ≤ F * (e / (2 * b) / (n * a)) := by
  have heQuarter : e ≤ 1 / 4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) hE4
  have hna : 0 < (n : ℝ) * a := by positivity
  have hbCube : b ≤ b ^ 3 := le_self_pow₀ hbOne (by norm_num)
  have hna3 : 3 ≤ (n : ℝ) * a := by nlinarith only [hn1, ha3]
  have hESquare : (E : ℝ) ≤ (E : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hFive : 5 * b ≤ F := by
    have hE16 : (16 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith only [hE4]
    have h1 := mul_le_mul hna3 hE16 (by norm_num) hna.le
    have hx := mul_le_mul hbCube h1 (by norm_num) (by positivity)
    linarith only [hx, hheight, hbOne]
  have hFOne : 1 ≤ F := by linarith
  have hWidth : 2 * b * (n * a) ≤ F * e := by
    rw [he, mul_one_div, le_div_iff₀ (by positivity)]
    have hCompare :=
      mul_le_mul_of_nonneg_left (mul_le_mul hbCube hESquare (by positivity) (by positivity)) hna.le
    have h0 : 0 ≤ (n : ℝ) * a * (b * E) := by positivity
    linarith only [hCompare, h0, hheight]
  refine ⟨hFive, ?_, ?_, ?_, ?_⟩
  · linarith only [hWidth, mul_nonneg hna.le (by linarith : 0 ≤ 2 * b - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ F) (by linarith : 0 ≤ 1 - e)]
  · rw [div_le_one (by positivity)]
    linarith
  · rw [div_le_one hna, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul hna3 hbOne zero_le_one hna.le, heQuarter]
  · rw [← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    linarith

-- Project 11 · P.M77216 · lines 135–147 · adapted
theorem scale_from_normalization (hbOne : 1 ≤ b) (hFive : 5 * b ≤ F) (hk : 0 < k)
    (he : e = 1 / E) (hheight : 320 * b ^ 3 * n * a * E ^ 2 ≤ F)
    (hσ' : ((k : ℝ) + 1) * F ^ 2 ≤ σ) :
    5 ≤ σ ∧ 320 * b ^ 3 * n * a / e ^ 2 ≤ σ := by
  have hFOne : 1 ≤ F := by linarith
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hScale : (k : ℝ) * F * F ≤ σ := by linarith only [hσ', sq_nonneg F]
  have hFScale : F ≤ k * F * F := by
    have := mul_le_mul hkOne (le_mul_of_one_le_left (by linarith) hFOne : F ≤ F * F) (by linarith)
      (by linarith)
    linarith only [this]
  have hσFive : 5 ≤ σ := by linarith only [hFScale, hScale, hFive, hbOne]
  have hLarge : 320 * b ^ 3 * n * a / e ^ 2 ≤ σ := by
    have heSquare : e ^ 2 = 1 / (E : ℝ) ^ 2 := by rw [he, div_pow, one_pow]
    rw [heSquare, div_div_eq_mul_div, div_one]
    linarith only [hheight, hFScale, hScale]
  exact ⟨hσFive, hLarge⟩

-- Project 11 · P.M77216 · lines 195–200 · adapted
theorem normalize_relative_upper {r : ℝ} (hF : 0 ≤ F) (hFive : 5 * b ≤ F)
    (hk : 0 < k) (hσ : 0 < σ) (hScale : ((k : ℝ) + 1) * F ^ 2 ≤ σ)
    (upper : r ≤ 5 * b / σ) : F * r ≤ 1 / k := by
  refine (mul_le_mul_of_nonneg_left upper hF).trans ?_
  rw [mul_div_assoc', div_le_div_iff₀ hσ (by positivity)]
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFive hF)
    (Nat.cast_nonneg (α := ℝ) k)
  linarith only [h5, hScale, sq_nonneg F]

-- Project 11 · P.M77216 · lines 227–237 · adapted
theorem normalize_relative_lower {r mass : ℝ} {m : ℕ} (hF : 0 ≤ F) (hb : 0 ≤ b)
    (hFive : 5 * b ≤ F) (hσ : 0 < σ) (hScale : ((k : ℝ) + 1) * F ^ 2 ≤ σ)
    (hleaves : (m : ℝ) ≤ k) (hmass : 2 ≤ F * mass)
    (lower : mass - (m + 1) * (5 * b / σ) ≤ r) : 1 ≤ F * r := by
  have loss : F * ((m + 1) * (5 * b / σ)) ≤ 1 := by
    rw [← mul_div_assoc, mul_div_assoc', div_le_one hσ]
    have h1 : ((m : ℝ) + 1) * (5 * b) ≤ ((k : ℝ) + 1) * F :=
      mul_le_mul (by linarith) hFive (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h1 hF, hScale]
  calc
    (1 : ℝ) ≤ F * mass - F * ((m + 1) * (5 * b / σ)) := by linarith only [hmass, loss]
    _ = F * (mass - (m + 1) * (5 * b / σ)) := by ring
    _ ≤ F * r := mul_le_mul_of_nonneg_left lower hF

end RationalAbcReading.LocalEstimate
