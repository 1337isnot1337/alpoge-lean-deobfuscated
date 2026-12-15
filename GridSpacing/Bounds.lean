import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Original mathematics by Alpöge, Anonymous and Claude, project-zeros. -/

namespace GridSpacing

open Filter

-- P.M36205 · line 13
noncomputable def step (h x : ℝ) := Real.log x / ⌈x ^ h * Real.log x⌉₊

/-- The spare unit in log x ≤ x − 1 pays for rounding up. -/
theorem roundedCount {a x : ℝ} (ha : 1 ≤ a) (hx : 0 < x) (hl : 1 ≤ Real.log x) :
    a * Real.log x ≤ (⌈a * Real.log x⌉₊ : ℝ) ∧
    (⌈a * Real.log x⌉₊ : ℝ) ≤ a * x := by
  refine ⟨Nat.le_ceil _, ?_⟩
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) (by linarith : 0 ≤ a)
  exact (Nat.ceil_lt_add_one (by nlinarith : 0 ≤ a * Real.log x)).le.trans (by linarith)

-- P.M36205 · lines 15–44 · adapted
theorem eventualBounds {h b : ℝ} (hh : 0 < h) (hb : 0 < b) : ∀ᶠ x : ℝ in atTop,
    1 < x ∧ x ^ (-(h + 1)) ≤ step h x ∧ step h x ≤ x ^ (-h) ∧ step h x ≤ b ∧
      1 ≤ ⌈x ^ h * Real.log x⌉₊ ∧ (⌈x ^ h * Real.log x⌉₊ : ℝ) ≤ x ^ (h + 1) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_neg_atTop hh).eventually (gt_mem_nhds hb)] with x hx hl hsmall
  have hx0 : 0 < x := by linarith
  have ha := Real.one_le_rpow hx.le hh.le
  obtain ⟨lo, hi⟩ := roundedCount ha hx0 hl
  rw [← Real.rpow_add_one hx0.ne'] at hi
  have hp : 0 < x ^ h * Real.log x := by exact mul_pos (by linarith) (by linarith)
  have hn := hp.trans_le lo
  have upper : step h x ≤ x ^ (-h) := by
    rw [step, Real.rpow_neg hx0.le, ← one_div, div_le_div_iff₀ hn (Real.rpow_pos_of_pos hx0 _)]
    simpa [mul_comm] using lo
  refine ⟨hx, ?_, upper, upper.trans hsmall.le, Nat.one_le_ceil_iff.mpr hp, hi⟩
  rw [step, Real.rpow_neg hx0.le, ← one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hx0 _) hn]
  rw [one_mul]
  exact hi.trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) hl)

end GridSpacing
