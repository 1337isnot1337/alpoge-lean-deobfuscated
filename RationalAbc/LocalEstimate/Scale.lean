import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import RationalAbc.LocalEstimate.Parameters

/-!
# Separation and truncation at the local scale

Write N = eσ / (2bna) and Δ = eN / (2b). A single lower bound on σ
makes Δ large enough to absorb the boundary loss and small compared
with N. The final strict inequality keeps the truncated region below
the cubic threshold σ³.
-/

open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M50915 · lines 5–47
private theorem bounds_of_large_scale (b n : ℕ) (a e σ : ℝ) (hb' : (1 : ℝ) ≤ b) (hn' : (1 : ℝ) ≤ n)
    (he0 : 0 < e) (he : e ≤ 1 / 4) (ha : 3 ≤ a) (hσ : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ) :
    80 * b ≤ e / (2 * b) * (e / (2 * b) / (n * a) * σ) ∧
    8 * (e / (2 * b) * (e / (2 * b) / (n * a) * σ)) ≤ e / (2 * b) / (n * a) * σ ∧
    2 * b * (e / (2 * b) * (e / (2 * b) / (n * a) * σ)) = e * (e / (2 * b) / (n * a) * σ) ∧
    24 * (e / (2 * b) / (n * a) * σ) ≤ σ ∧ 3 * σ ≤ n * a * σ ∧
    8 * b * (n * a * σ * (e / (2 * b) / (n * a) * σ)) ≤ σ ^ 2 ∧ 1000 * b * n ≤ σ ∧
    b * (σ ^ 2 + e / (2 * b) * (e / (2 * b) / (n * a) * σ) + 2) < σ ^ 3 := by
  set N := e / (2 * b) / (n * a) * σ with hNdef
  set Δ := e / (2 * b) * N with hΔdef
  have hbpos : (0 : ℝ) < b := by linarith
  have ha0 : 0 < a := by linarith
  have hna : (3 : ℝ) ≤ n * a := by nlinarith
  have hK : 320 * (b : ℝ) ^ 3 * n * a ≤ e ^ 2 * σ := by
    rwa [div_le_iff₀ (by positivity), mul_comm σ] at hσ
  have hσpos : 0 < σ := by
    have : 0 < e ^ 2 * σ := lt_of_lt_of_le (by positivity) hK
    exact pos_of_mul_pos_right this (by positivity)
  have hN : N = e * σ / (2 * b * (n * a)) := by rw [hNdef]; field_simp
  have hΔ : Δ = e ^ 2 * σ / (4 * b ^ 2 * (n * a)) := by rw [hΔdef, hNdef]; field_simp; ring
  have hNnonneg : 0 ≤ N := by positivity
  have hu : e / (2 * b) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hNsmall : 24 * N ≤ σ := by
    rw [hN, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb' hσpos.le]
  have hbCube : (b : ℝ) ≤ b ^ 3 := by nlinarith
  -- Use e² ≤ 1/16 and a ≥ 3 before weakening 15360bn to 1000bn.
  have hσlarge : 15360 * (b : ℝ) * n ≤ σ := by
    have heSq : e ^ 2 ≤ 1 / 16 := by nlinarith
    have : 16 * (320 * (b : ℝ) ^ 3 * n * a) ≤ σ := by
      nlinarith [mul_le_mul_of_nonneg_right heSq hσpos.le]
    nlinarith [mul_le_mul_of_nonneg_right hbCube (by positivity : (0 : ℝ) ≤ n)]
  have hΔsmall : 8 * Δ ≤ N := by rw [hΔdef]; nlinarith
  refine ⟨?_, hΔsmall, ?_, hNsmall, by nlinarith, ?_, by nlinarith, ?_⟩
  · rw [hΔ, le_div_iff₀ (by positivity)]; nlinarith
  · rw [hΔdef]; field_simp
  · rw [hN]
    have : n * a * σ * (e * σ / (2 * b * (n * a))) = e * σ ^ 2 / (2 * b) := by field_simp
    rw [this, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ b * σ ^ 2)]
  -- Bound each of the three summands in b(σ² + Δ + 2).
  · have hσ1 : 15360 * (b : ℝ) ≤ σ := by nlinarith
    have hΔle : Δ ≤ σ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hσ1 (sq_nonneg σ), mul_le_mul_of_nonneg_left hσ1 hσpos.le]

-- Project 11 · P.M50915 · lines 49–53
theorem scale_inequalities : ScaleInequalities := by
  intro b n a e σ P hS hP
  subst hP
  obtain ⟨hb, hn, ⟨he0, he⟩, ⟨ha, -⟩, hσ⟩ := hS
  exact bounds_of_large_scale b n a e σ (by exact_mod_cast hb) (by exact_mod_cast hn) he0 he ha hσ

end RationalAbcReading.LocalEstimate
