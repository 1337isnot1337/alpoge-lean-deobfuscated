/- Reading edition
Combines individual integer rescaling inequalities over a finite family to bound the
weighted loss using the parameter constraint on Δ and r.
-/

import P.ExplicitBounds.B.BoundedIntegerWeightRescaling
section

namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
theorem weighted_loss_le_scaled_positive_part {N r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) {l s₃ size2 : ℝ}
    (hl : 0 ≤ l) (hs : 0 ≤ s₃) (hlg : 0 ≤ size2) :
    l * (((∑ i, a i : ℕ) : ℝ) - 1) * size2 - (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a i : ℕ) : ℝ) *
        size2) ≤
      max 0 (l * (((∑ i, reducedExponent r a i : ℕ) : ℝ) - 1) - s₃) * (exponentDivisor r a : ℝ) * size2 := by
  obtain ⟨-, hRAux, -, hkA⟩ := scaled_weight_sum_bounds N r a hr
  have hrCastPos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hKNonneg : (0 : ℝ) ≤ exponentDivisor r a := Nat.cast_nonneg _
  have hR : 0 ≤ max 0 (l * (((∑ i, reducedExponent r a i : ℕ) : ℝ) - 1) - s₃) * (exponentDivisor r a : ℝ) * size2 :=
    mul_nonneg (mul_nonneg (le_max_left _ _) hKNonneg) hlg
  rcases Nat.eq_zero_or_pos (∑ i, a i) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have e0 : l * (0 - 1) * size2 - (l * ((N : ℝ) + 1) / r + s₃) * (0 * size2) = -(l * size2) := by ring
    rw [e0]
    linarith [mul_nonneg hl hlg]
  · have hKLeSum : (exponentDivisor r a : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast hkA hpos
    set A : ℝ := ((∑ i, a i : ℕ) : ℝ)
    set E : ℝ := ((∑ i, reducedExponent r a i : ℕ) : ℝ)
    set k : ℝ := (exponentDivisor r a : ℝ)
    have h1 : (l * (E - 1) - s₃) * k * size2 ≤ max 0 (l * (E - 1) - s₃) * k * size2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hKNonneg) hlg
    have h2 : l * (A - 1 - ((N : ℝ) + 1) * A / r) * size2 ≤ l * (k * (E - 1)) * size2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRAux hl) hlg
    have h3 : s₃ * k * size2 ≤ s₃ * A * size2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKLeSum hs) hlg
    have e1 : (l * (E - 1) - s₃) * k * size2 = l * (k * (E - 1)) * size2 - s₃ * k * size2 := by ring
    have e2 : l * (A - 1) * size2 - (l * ((N : ℝ) + 1) / r + s₃) * (A * size2) =
        l * (A - 1 - ((N : ℝ) + 1) * A / r) * size2 - s₃ * A * size2 := by ring
    rw [e2]
    linarith

theorem sum_weighted_rescaling_loss_bound : WeightedExponentRescalingBound := by
  intro N d r l s₃ Δ J ι _ a size2 hr hl hs hΔ hBound hlg hLogAux hS
  have hrCastPos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc : 0 ≤ l * ((N : ℝ) + 1) / r + s₃ := by positivity
  have hsum := Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) =>
    weighted_loss_le_scaled_positive_part hr (a P) hl hs (hlg P)
  have e : ∑ P, (l * (((∑ i, a P i : ℕ) : ℝ) - 1) * size2 P -
        (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a P i : ℕ) : ℝ) * size2 P)) =
      l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * size2 P -
        (l * ((N : ℝ) + 1) / r + s₃) * ∑ P, ((∑ i, a P i : ℕ) : ℝ) * size2 P := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun P _ => by ring
  rw [e] at hsum
  have hScaledSLe := mul_le_mul_of_nonneg_left hS hc
  have hRatioLeQuarterDelta : ((N : ℝ) + 1) * (6 * N) / r ≤ Δ / 4 := by
    rw [div_le_iff₀ hrCastPos]
    nlinarith
  have hLDJNonneg : 0 ≤ l * d * J := by positivity
  have h4 : ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) ≤ Δ / 4 * (l * d * J) :=
    mul_le_mul_of_nonneg_right hRatioLeQuarterDelta hLDJNonneg
  have hProductExpand : (l * ((N : ℝ) + 1) / r + s₃) * (6 * (d : ℝ) * N * J) =
      ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) + 6 * (d : ℝ) * N * s₃ * J := by ring
  have hQuarterDeltaMul : Δ / 4 * (l * d * J) = l * d * Δ * J / 4 := by ring
  linarith

end ArithBounds.SubspaceTheorem2
