/- Reading edition
Bounds a sum of weighted squared discrepancies between leaf values and window indicators
by the logarithmic lengths of two transition intervals plus Aη.
-/

module
public import P.AuxiliaryBounds.R.RampApproximationErrorBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal
noncomputable section
namespace ZeroEstimates
namespace LogWindowWeights

variable {A : ℕ} {φ : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ}

theorem leaf_discrepancy_sum_le (g : ExtendedGridPoint) {ψ : ℝ → ℝ} (hPsiMeas : Measurable ψ) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (hSupportIn : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂))
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hPLeQFirst : P₁ ≤ Q₁) (hPLeQSecond : P₂ ≤ Q₂) (u v : ℕ → ℝ) (iA : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hu : ∀ α < A, 0 < u α)
    (hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η)
    {j₀ : ℝ} (hGridLowerBound : 0 < j₀)
    (hsplit : ∀ μ, j₀ < μ → (ψ μ = 1 - φ μ ∧ ∀ α < A, μ < v α) ∨
      (ψ μ = 0 ∧ ∀ α < A, g.β * Real.exp (iA α * g.η) < μ)) :
    ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
        (clippedAffineRamp A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
      (Real.log Q₁ - Real.log P₁) + (Real.log Q₂ - Real.log P₂) + A * g.η := by
  have hSqErrLe : ∀ α < A, ∀ μ, j₀ < μ →
      (clippedAffineRamp A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 ≤
        (clippedAffineRamp A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0)) := by
    intro α hα μ hμ
    have hμ0 : 0 < μ := lt_trans hGridLowerBound hμ
    have hSubNonneg := sub_nonneg.2 (indicator_le_ramp A α (φ μ))
    have hIndNonneg : (0 : ℝ) ≤ if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0 := by
      split_ifs <;> norm_num
    have hIndOneNonneg : (0 : ℝ) ≤ if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0 := by split_ifs <;> norm_num
    rcases hsplit μ hμ with ⟨hψ, hFirstCase⟩ | ⟨hψ, hAbove3⟩
    · have hcomp := ramp_add_reflect_eq_one hα (φ μ)
      rw [hψ, show clippedAffineRamp A (A - 1 - α) (1 - φ μ) = 1 - clippedAffineRamp A α (φ μ) by linarith]
      have h1 := sq_sub_indicator_le (S := if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ v α then (1 : ℝ) else 0)
        (left_leaf_le_one A α (φ μ)) (by split_ifs <;> simp) (by split_ifs <;> simp)
        (indicator_le_ramp A α (φ μ))
      have h2 := abs_indicator_sub_le_endpoints (hU α hα).1 (le_refl (v α)) (hI α hα μ hμ0) Iff.rfl
      have h3 : (if v α ≤ μ ∧ μ ≤ v α then (1 : ℝ) else 0) = 0 :=
        if_neg (fun h => by linarith [h.1, hFirstCase α hα])
      have h4 : (1 - clippedAffineRamp A α (φ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 =
          (clippedAffineRamp A α (φ μ) - if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ v α then 1 else 0) ^ 2 := by
        by_cases hμU : μ ≤ g.β * Real.exp (iA α * g.η)
        · rw [if_pos hμU, if_neg (fun h => by linarith [h.1])]
          ring
        · rw [if_neg hμU, if_pos ⟨lt_of_not_ge hμU, (hFirstCase α hα).le⟩]
          ring
      rw [h4]
      linarith
    · rw [hψ, leftLeaf_zero, if_neg (not_le.2 (hAbove3 α hα))]
      have h0 : ((0 : ℝ) - 0) ^ 2 = 0 := by norm_num
      rw [h0]
      linarith
  refine le_trans (sum_integral_le_log_window_lengths measurableSet_Ioi
    (fun α μ => (clippedAffineRamp A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ)
    (fun α => ((((continuous_leftLeaf A (A - 1 - α)).measurable.comp hPsiMeas).sub
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)).pow_const 2).div measurable_id)
    u (fun α => g.β * Real.exp (iA α * g.η)) (fun _ => 1) (fun _ => 1) hP₁ hP₂ hPLeQFirst hPLeQSecond
    (fun α hα => ⟨hu α hα, (hU α hα).1⟩) (fun _ _ => ⟨one_pos, le_rfl⟩)
    (fun α _ μ hμ => div_nonneg (sq_nonneg _) (le_of_lt (lt_trans hGridLowerBound hμ))) ?_ ?_) ?_
  · intro α hα μ hμ
    have hμ' : (0 : ℝ) < μ := lt_trans hGridLowerBound hμ
    refine div_le_sum_indicator_inv hμ' ?_ rfl
    linarith [hSqErrLe α hα μ hμ, ramp_sub_indicator_le_two_windows hx hSupportIn hμ' hα]
  · intro μ hμ
    have hμ' : (0 : ℝ) < μ := lt_trans hGridLowerBound hμ
    calc ∑ α ∈ Finset.range A,
          (clippedAffineRamp A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ
        ≤ ∑ α ∈ Finset.range A, ((clippedAffineRamp A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ :=
          Finset.sum_le_sum fun α hα =>
            div_le_div_of_nonneg_right (hSqErrLe α (Finset.mem_range.1 hα) μ hμ) hμ'.le
      _ = (∑ α ∈ Finset.range A, (clippedAffineRamp A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ ((if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ :=
          div_le_div_of_nonneg_right (by linarith [sum_leftLeaf_sub_le (A := A) hx hSupportIn hμ']) hμ'.le
      _ = _ := by
          rw [indicator_inv_eq_ite, indicator_inv_eq_ite, add_div, add_div, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun α _ => by rw [indicator_inv_eq_ite, indicator_inv_eq_ite, add_div]
  · have hs : ∑ α ∈ Finset.range A, ((Real.log (g.β * Real.exp (iA α * g.η)) - Real.log (u α)) +
        (Real.log 1 - Real.log 1)) ≤ ∑ α ∈ Finset.range A, g.η :=
      Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_range.1 hα
        have h1 := log_sub_log_le_of_lt_mul_exp (hu α hα') (by have := g.beta_pos; positivity) (hU α hα').2
        linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith

end LogWindowWeights
end ZeroEstimates
