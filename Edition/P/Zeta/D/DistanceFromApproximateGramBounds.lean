/- Reading edition
Combines norm bounds, two Gram lower bounds and a Gram upper bound on the box sum to
control the squared distance between two points.
-/

module

public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section

namespace ZetaTheory.ZeroDensityData2.ExistenceBounds

open AuxiliaryTheory MetricCone

variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem dist_sq_le_of_gram_bounds2 {x₁ x₂ Φ R : X} {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (h₁ : norm2 x₁ ≤ s + ε)
    (h₂ : norm2 x₂ ≤ s + ε) (hΦ : dist Φ R ≤ s + ε) (h₁' : s ^ 2 - ε ≤ pairing2 Φ x₁) (h₂' : s ^ 2 - ε ≤ pairing2 Φ x₂)
    (hR : pairing2 R (x₁ ⊞₂ x₂) ≤ norm2 (x₁ ⊞₂ x₂) * ε) : dist x₁ x₂ ^ 2 ≤ 8 * ε * (3 * s + 2 * ε + 1) := by
  have hb := inner_box_left_of_compatible Φ x₁ x₂
  have hl : pairing2 (x₁ ⊞₂ x₂) Φ - pairing2 (x₁ ⊞₂ x₂) R ≤ norm2 (x₁ ⊞₂ x₂) * dist Φ R := inner_sub_le_norm_mul_dist _ _ _
  rw [inner_comm (x₁ ⊞₂ x₂) Φ, inner_comm (x₁ ⊞₂ x₂) R] at hl
  have hn := normOf_nonneg (x₁ ⊞₂ x₂)
  have hn₁ := normOf_nonneg x₁
  have hn₂ := normOf_nonneg x₂
  have key : 2 * (s ^ 2 - ε) ≤ norm2 (x₁ ⊞₂ x₂) * (s + 2 * ε) := by nlinarith
  have hd : dist x₁ x₂ ^ 2 = 2 * (norm2 x₁ ^ 2 + norm2 x₂ ^ 2) - norm2 (x₁ ⊞₂ x₂) ^ 2 := by
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_box_sq]; ring
  have hsq : norm2 x₁ ^ 2 + norm2 x₂ ^ 2 ≤ 2 * (s + ε) ^ 2 := by nlinarith
  rw [hd]
  rcases le_or_gt (s ^ 2) ε with hSqLe21 | hSqLe21
  · nlinarith
  · have hpos : 0 < s + 2 * ε := by nlinarith
    have hNormProdSqLower : (2 * (s ^ 2 - ε)) ^ 2 ≤ (norm2 (x₁ ⊞₂ x₂) * (s + 2 * ε)) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) key 2
    have hPolyProductLe : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
        (2 * (s ^ 2 - ε)) ^ 2 := by
      nlinarith [mul_nonneg hε hs, mul_nonneg (mul_nonneg hε hs) hs, mul_nonneg (mul_nonneg hε hε) hs,
        mul_nonneg hε (mul_nonneg hε hε)]
    have hq : 4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1) ≤ norm2 (x₁ ⊞₂ x₂) ^ 2 := by
      have h3 : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
          norm2 (x₁ ⊞₂ x₂) ^ 2 * (s + 2 * ε) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    nlinarith

end ZetaTheory.ZeroDensityData2.ExistenceBounds

end
