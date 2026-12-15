/- Reading edition
Combines compatible periods, the cyclic torsion discriminant identity and lattice
estimates to obtain a lower bound for the normalized complex torsion product.
-/

module

public import P.Consequences.E.EllipticImageReductionStatements

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open WeierstrassCurve

private theorem invariant_size_pos {W : WeierstrassCurve ℂ} (hΔ : W.Δ ≠ 0) : 0 < invariantSize W := by
  rcases eq_or_ne W.c₄ 0 with h₄ | h₄
  · have h₆ : W.c₆ ≠ 0 := by
      rintro h₆
      apply hΔ
      have h := W.c_relation
      rw [h₄, h₆] at h
      simpa using h
    exact lt_max_of_lt_right (pow_pos (norm_pos_iff.2 h₆) 2)
  · exact lt_max_of_lt_left (pow_pos (norm_pos_iff.2 h₄) 3)

private theorem invariant_size_le_of_discriminant_ne_zero {W : WeierstrassCurve ℂ} (hΔ : W.Δ ≠ 0) :
    invariantSize W ≤ 1729 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
  have hM : 1 ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ := le_max_left _ _
  have hD : 0 ≤ ‖W.Δ‖ := norm_nonneg _
  have h₄ : ‖W.c₄‖ ^ 3 ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
    have h : ‖W.c₄‖ ^ 3 = ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
      rw [← norm_pow, ← norm_mul, div_mul_cancel₀ _ hΔ]
    rw [h]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hD
  have h₆ : ‖W.c₆‖ ^ 2 ≤ ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by
    have h : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    calc ‖W.c₆‖ ^ 2 = ‖W.c₄ ^ 3 - 1728 * W.Δ‖ := by rw [← norm_pow, h]
      _ ≤ ‖W.c₄ ^ 3‖ + ‖1728 * W.Δ‖ := norm_sub_le _ _
      _ = ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by rw [norm_pow, norm_mul]; norm_num
  have hDeltaLeMax : ‖W.Δ‖ ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := le_mul_of_one_le_left hD hM
  exact max_le (by nlinarith) (by nlinarith)

theorem complex_product_bound_of_periods : ComplexProductBoundFromPeriods := by
  intro hU hR hC₀ hC0 W p T hΔ hp hp3 hT
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨L', hLatticeRel, hL'⟩ := hR W L p T hΔ hL hp hp3 hT
  have hS := invariant_size_pos hΔ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ha : 0 < invariantSize W ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hS _
  have hInvariantPow : (invariantSize W ^ (-(1 / 12 : ℝ))) ^ 12 = (invariantSize W)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS.le]
    norm_num [Real.rpow_neg_one]
  have hLatticeLowerBound : ∀ ω ∈ L'.lattice, ω ≠ 0 → invariantSize W ^ (-(1 / 12 : ℝ)) / p ≤ ‖ω‖ := by
    intro ω hω hOmegaNeZero
    have h := hC0 W L hL _ (hLatticeRel ω hω) (mul_ne_zero (by exact_mod_cast hp.ne_zero) hOmegaNeZero)
    rw [norm_mul, Complex.norm_natCast] at h
    rw [div_le_iff₀ hp0]
    linarith
  have hdisc : ‖latticeDiscriminant2 L'‖ ≤ (latticeDiscriminantConstant : ℝ) * (p : ℝ) ^ 12 * invariantSize W :=
    calc ‖latticeDiscriminant2 L'‖
        ≤ (latticeDiscriminantConstant : ℝ) / (invariantSize W ^ (-(1 / 12 : ℝ)) / p) ^ 12 :=
          hC₀ L' _ (div_pos ha hp0) hLatticeLowerBound
      _ = (latticeDiscriminantConstant : ℝ) * (p : ℝ) ^ 12 * invariantSize W := by
          rw [div_pow, hInvariantPow, div_div_eq_mul_div, div_inv_eq_mul]
  have hconst : 1729 * (latticeDiscriminantConstant : ℝ) ≤ torsionProductConstant := by
    norm_num [latticeDiscriminantConstant, torsionProductConstant]
  have hDeltaNormPos : 0 < ‖W.Δ‖ := norm_pos_iff.2 hΔ
  have h : 1 * ‖W.Δ‖ ≤ (torsionProductConstant : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ *
      ‖normalizedTorsionProduct W p T‖ * ‖W.Δ‖ :=
    calc 1 * ‖W.Δ‖ = ‖latticeDiscriminant2 L'‖ * ‖normalizedTorsionProduct W p T‖ := by
          rw [one_mul, ← norm_mul, hL']
      _ ≤ (latticeDiscriminantConstant : ℝ) * (p : ℝ) ^ 12 * invariantSize W * ‖normalizedTorsionProduct W p T‖ := by gcongr
      _ ≤ (latticeDiscriminantConstant : ℝ) * (p : ℝ) ^ 12 * (1729 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖) *
          ‖normalizedTorsionProduct W p T‖ := by gcongr; exact invariant_size_le_of_discriminant_ne_zero hΔ
      _ = 1729 * (latticeDiscriminantConstant : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ *
          ‖normalizedTorsionProduct W p T‖ * ‖W.Δ‖ := by ring
      _ ≤ _ := by gcongr
  exact le_of_mul_le_mul_right h hDeltaNormPos

end ArithmeticResults.EllipticArithmetic
