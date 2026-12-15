/- Reading edition
Proves the finite base cover reduction by splitting a total D into partial sums over
initial and final index ranges and tracking a row schedule bound.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem finite_base_cover_reduction_holds : BoundedFibersAlias := by
  intro n D m hTotal hBound sum hRowSchedule
  have cut : ∀ k ≤ n, ∑ i ∈ range k, m i + ∑ i ∈ Ico k n, m i = D ∧ k * ∑ i ∈ Ico k n, m i ≤ ∑ i ∈ range n, m i * i :=
    fun k hk => ⟨(sum_range_add_sum_Ico _ hk).trans sum, by
      rw [mul_sum, ← sum_range_add_sum_Ico _ hk]
      exact le_add_left (sum_le_sum fun i hi => mul_comm (m i) i ▸ Nat.mul_le_mul_right _ (mem_Ico.1 hi).1)⟩
  obtain ⟨a1, a2⟩ := cut 1 (by omega)
  rcases lt_or_ge D 10 with h | h
  · exact ⟨(Nat.mul_le_mul_right _ (by omega : n ≤ 2000)).trans (by omega), by omega⟩
  obtain ⟨k, hTwoKLeN, hTenKLeD, hNLe400K⟩ : ∃ k, 2 * k ≤ n ∧ 10 * k ≤ D ∧ n ≤ 400 * k := ⟨max 1 (n / 200), by omega⟩
  obtain ⟨hSplitSum, hWeighted⟩ := cut k (by omega)
  have hPrefixLe := sum_le_card_nsmul (range k) _ _ fun i _ => hRowSchedule i
  rw [← mul_sum, card_range, smul_eq_mul] at hPrefixLe
  have hMulLe := Nat.mul_le_mul_right D hTwoKLeN
  have hThreeSumLe : 3 * ∑ i ∈ range k, m i ≤ 3 * k + 2 * D := le_of_mul_le_mul_left (a := n) (by linarith) (by omega)
  have hNDLe : n * D ≤ 2000 * ∑ i ∈ range n, m i * i :=
    (Nat.mul_le_mul hNLe400K (by omega : D ≤ 5 * ∑ i ∈ Ico k n, m i)).trans (by linarith)
  refine ⟨(Nat.mul_le_mul_left n (by omega)).trans hNDLe, fun h => ?_⟩
  have := Nat.mul_le_mul_left n h
  omega

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
