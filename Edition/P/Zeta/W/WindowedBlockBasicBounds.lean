/- Reading edition
Proves measurability and nonnegativity of individual shifted step profiles and establishes
measurability, pointwise upper and lower bounds, and interval support for the windowed
block profile.
-/

module

public import P.Zeta.T.TargetBlockApproximationDefinitions
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace ZetaTheory.TargetApprox.WindowedBlock

open MeasureTheory

namespace BasicBounds

theorem measurable_shiftedStep (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (shiftedStepFunction η ψ s) := by
  unfold shiftedStepFunction
  refine Measurable.ite (measurableSet_Ici : MeasurableSet (Set.Ici ((s : ℝ) * η))) ?_
    measurable_const
  exact (measurable_from_nat (f := ψ)).comp
    (Nat.measurable_floor.comp ((measurable_id.sub_const ((s : ℝ) * η)).div_const η))

theorem first_variable_coeff_nonneg {ψ : ℕ → ℝ} (hPsiNonneg : ∀ k, 0 ≤ ψ k) (η : ℝ) (s : ℕ) (u : ℝ) :
    0 ≤ shiftedStepFunction η ψ s u := by
  unfold shiftedStepFunction
  split_ifs
  · exact hPsiNonneg _
  · exact le_rfl

end BasicBounds

theorem windowedBlock_basic_bounds {η β a Δ : ℝ} (hη : 0 < η) (hEtaLeBeta : η ≤ β) (hBetaLe6 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (hPsiNonneg : ∀ k, 0 ≤ ψ k)
    (hPsiEqBeta : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    Measurable (dampedBlockSum η β a Δ ψ) ∧
      (∀ u, 0 ≤ dampedBlockSum η β a Δ ψ u ∧ dampedBlockSum η β a Δ ψ u ≤ profileSum η β ψ) ∧
      (∀ u, u ∉ Set.Ico a (a + Δ) → dampedBlockSum η β a Δ ψ u = 0) := by
  refine ⟨?_, fun u => ⟨?_, ?_⟩, fun u hu => ?_⟩
  · unfold dampedBlockSum
    exact (Real.measurable_exp.comp (measurable_id.div_const 2).neg).mul
      (Finset.measurable_sum _ fun s _ =>
        measurable_const.mul (BasicBounds.measurable_shiftedStep η ψ s))
  · unfold dampedBlockSum
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun s _ =>
      mul_nonneg (Real.exp_pos _).le (BasicBounds.first_variable_coeff_nonneg hPsiNonneg η s u))
  · have hExpTermLe : ∀ s ∈ blockIndices η β a Δ,
        Real.exp (-(u / 2)) * (Real.exp ((s : ℝ) * η / 2) * shiftedStepFunction η ψ s u) ≤
          if (s : ℝ) * η ≤ u then ψ (⌊u / η⌋₊ - s) else 0 := by
      intro s _
      unfold shiftedStepFunction
      split_ifs with h
      · have hk : ⌊(u - (s : ℝ) * η) / η⌋₊ = ⌊u / η⌋₊ - s := by
          rw [sub_div, mul_div_cancel_right₀ _ hη.ne', Nat.floor_sub_natCast]
        rw [hk, ← mul_assoc, ← Real.exp_add]
        have he : Real.exp (-(u / 2) + (s : ℝ) * η / 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by linarith)
        exact mul_le_of_le_one_left (hPsiNonneg _) he
      · simp
    calc dampedBlockSum η β a Δ ψ u
        = ∑ s ∈ blockIndices η β a Δ,
            Real.exp (-(u / 2)) * (Real.exp ((s : ℝ) * η / 2) * shiftedStepFunction η ψ s u) := by
          unfold dampedBlockSum
          rw [Finset.mul_sum]
      _ ≤ ∑ s ∈ blockIndices η β a Δ, if (s : ℝ) * η ≤ u then ψ (⌊u / η⌋₊ - s) else 0 :=
          Finset.sum_le_sum hExpTermLe
      _ = ∑ s ∈ (blockIndices η β a Δ).filter (fun s : ℕ => (s : ℝ) * η ≤ u), ψ (⌊u / η⌋₊ - s) :=
          (Finset.sum_filter _ _).symm
      _ = ∑ k ∈ ((blockIndices η β a Δ).filter (fun s : ℕ => (s : ℝ) * η ≤ u)).image
            (fun s : ℕ => ⌊u / η⌋₊ - s), ψ k := by
          rw [Finset.sum_image]
          intro x hx y hy hxy
          have hx' := (Finset.mem_filter.1 hx).2
          have hy' := (Finset.mem_filter.1 hy).2
          have hxn : x ≤ ⌊u / η⌋₊ := Nat.le_floor ((le_div_iff₀ hη).2 hx')
          have hYLeFloor : y ≤ ⌊u / η⌋₊ := Nat.le_floor ((le_div_iff₀ hη).2 hy')
          simp only at hxy
          omega
      _ ≤ profileSum η β ψ := by
          unfold profileSum
          rw [← Finset.sum_filter_of_ne (p := fun k => k < ⌊β / η⌋₊ + 1) ?_]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hPsiNonneg k
            intro k hk
            exact Finset.mem_range.2 (Finset.mem_filter.1 hk).2
          · intro k _ hk
            by_contra hlt
            apply hk
            apply hPsiEqBeta
            have h1 : β / η < k := lt_of_lt_of_le (Nat.lt_floor_add_one _)
              (by exact_mod_cast not_lt.1 hlt)
            have h2 : β < k * η := (div_lt_iff₀ hη).1 h1
            nlinarith
  · unfold dampedBlockSum
    rw [Finset.sum_eq_zero, mul_zero]
    intro s hs
    simp only [blockIndices, Finset.mem_filter] at hs
    obtain ⟨-, hs1, hsTail⟩ := hs
    rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hu
    unfold shiftedStepFunction
    split_ifs with h
    · rcases hu with hu | hu
      · linarith
      · have hfl := Nat.lt_floor_add_one ((u - (s : ℝ) * η) / η)
        have h3 : u - (s : ℝ) * η < ((⌊(u - (s : ℝ) * η) / η⌋₊ : ℝ) + 1) * η :=
          (div_lt_iff₀ hη).1 hfl
        rw [hPsiEqBeta _ (by linarith), mul_zero]
    · rw [mul_zero]

end ZetaTheory.TargetApprox.WindowedBlock
