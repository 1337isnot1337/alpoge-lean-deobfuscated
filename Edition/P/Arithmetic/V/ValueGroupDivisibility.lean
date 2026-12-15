/- Reading edition
Shows a vanishing sum forces two equal valuations, that roots of base values are base
values, and combines these to describe valuation values on an extension.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem exists_equal_val_of_sum_zero {R ι : Type} [Field R] (v : Valuation R ℝ≥0) (s : Finset ι) (t : ι → R)
    (hNonzero : s.Nonempty) (ht : ∀ k ∈ s, v (t k) ≠ 0) (hsum : ∑ k ∈ s, t k = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (t i) = v (t j) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun k => v (t k)) hNonzero
  have hlt : v (∑ i ∈ s.erase k, t i) < v (t k) := by
    refine v.map_sum_lt (ht k hk) fun i hi => ?_
    exact lt_of_le_of_ne (hmax i (Finset.mem_of_mem_erase hi))
      (hcon i (Finset.mem_of_mem_erase hi) k hk (Finset.ne_of_mem_erase hi))
  have h := v.map_add_eq_of_lt_right hlt
  rw [add_comm, Finset.add_sum_erase s t hk, hsum, map_zero] at h
  exact ht k hk h.symm

theorem exists_val_eq_of_pow {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}
    (hb : IsResidueSetting L b) {x : ℝ≥0} {n : ℕ} (hn : 0 < n) {c : Ω} (hc : x ^ n = b c) :
    ∃ d, x = b d := by
  have := hb.closed
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  refine ⟨d, pow_left_injective (M := ℝ≥0) hn.ne' ?_⟩
  simp only [← map_pow, hd, hc]

theorem extension_value_group_holds : ValueGroupAlgebraicStep := by
  intro L Ω F _ _ _ _ _ b hb K _ _ _ _ _ w₀ w h₀ hw
  have hValAlg : ∀ c, w (algebraMap Ω F c) = b c := fun c => by
    rw [IsScalarTower.algebraMap_apply Ω K F, hw, h₀.1]
  refine ⟨hValAlg, fun f => ?_⟩
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  obtain ⟨p, hp0, hpf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) f
  have hsum : ∑ k ∈ p.support, algebraMap K F (p.coeff k) * f ^ k = 0 := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def] at hpf
    exact hpf
  have hwf : w f ≠ 0 := (Valuation.ne_zero_iff w).2 hf
  have hnz : ∀ k ∈ p.support, w (algebraMap K F (p.coeff k) * f ^ k) ≠ 0 := by
    intro k hk
    rw [map_mul, map_pow, hw]
    exact mul_ne_zero ((Valuation.ne_zero_iff w₀).2 (mem_support_iff.1 hk)) (pow_ne_zero _ hwf)
  obtain ⟨i, hi, j, hj, hij, heq⟩ := exists_equal_val_of_sum_zero w p.support _
    (nonempty_support_iff.2 hp0) hnz hsum
  rw [map_mul, map_mul, map_pow, map_pow, hw, hw] at heq
  obtain ⟨ci, hci⟩ := h₀.2 (p.coeff i)
  obtain ⟨coeffPreimage, hcj⟩ := h₀.2 (p.coeff j)
  have hbNe2 : b coeffPreimage ≠ 0 := hcj ▸ (Valuation.ne_zero_iff w₀).2 (mem_support_iff.1 hj)
  have hbNe : b ci ≠ 0 := hci ▸ (Valuation.ne_zero_iff w₀).2 (mem_support_iff.1 hi)
  rw [hci, hcj] at heq
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine exists_val_eq_of_pow hb (n := m + 1) (Nat.succ_pos m) (c := ci / coeffPreimage) ?_
    rw [map_div₀]
    rw [eq_div_iff hbNe2]
    have hxi : w f ^ i ≠ 0 := pow_ne_zero _ hwf
    apply mul_left_cancel₀ hxi
    calc w f ^ i * (w f ^ (m + 1) * b coeffPreimage) = b coeffPreimage * w f ^ (i + m + 1) := by ring
      _ = b ci * w f ^ i := heq.symm
      _ = w f ^ i * b ci := by ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine exists_val_eq_of_pow hb (n := m + 1) (Nat.succ_pos m) (c := coeffPreimage / ci) ?_
    rw [map_div₀]
    rw [eq_div_iff hbNe]
    have hxj : w f ^ j ≠ 0 := pow_ne_zero _ hwf
    apply mul_left_cancel₀ hxj
    calc w f ^ j * (w f ^ (m + 1) * b ci) = b ci * w f ^ (j + m + 1) := by ring
      _ = b coeffPreimage * w f ^ j := heq
      _ = w f ^ j * b coeffPreimage := by ring

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
