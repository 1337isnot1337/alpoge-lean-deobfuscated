/- Reading edition
Shows that the scale parameter is eventually positive and negligible compared with the
main growth, and that quantities bounded linearly by the scale have vanishing normalized
logarithmic contributions.
-/

module
public import P.Auxiliary.U.UltralimitConeRenamingAndTruncation

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoundedRoots
variable {R : GrowthScale} (S : FinitePlace2 R)

theorem eventually_lam_pos : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < S.lam i :=
  ((S.tendsto_lambda_atTop.mono_left R.hU).eventually_gt_atTop 0).mono fun _ h => by exact_mod_cast h

theorem tendsto_lam_div_J : Tendsto (fun i => (S.lam i : ℝ) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have hIndexJ := R.hIndexJ.mono_left R.hU
  refine squeeze_zero' ?_ ?_ ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp hIndexJ)
  · filter_upwards [hIndexJ.eventually_gt_atTop 0] with i hi
    positivity
  · filter_upwards [R.hU S.eventualGrowthBound, hIndexJ.eventually_gt_atTop 0] with i hl hi
    rw [Function.comp_apply, div_le_iff₀ hi, ← Real.rpow_add_one hi.ne']
    exact hl.trans_eq (by norm_num)

variable {S} {ρ : ℕ → ℕ} {c : ℝ}

theorem exists_limit_range_div_lam (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ q, Tendsto (fun i => (ρ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 q) := by
  have hs : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) / S.lam i ∈ Set.Icc 0 c := by
    filter_upwards [h, eventually_lam_pos S] with i hi hl
    exact ⟨by positivity, (div_le_iff₀ hl).2 hi⟩
  obtain ⟨q, -, hq⟩ := isCompact_Icc.ultrafilter_le_nhds
    (R.U.map fun i => (ρ i : ℝ) / S.lam i) (le_principal_iff.2 (Filter.mem_map.2 hs))
  exact ⟨q, hq⟩

theorem tendsto_log_range_div_J (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => Real.log (ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have hIndexJ := (R.hIndexJ.mono_left R.hU).eventually_gt_atTop 0
  refine squeeze_zero' ?_ ?_ (by simpa using (tendsto_lam_div_J S).const_mul c)
  · filter_upwards [hIndexJ] with i hi
    exact div_nonneg (Real.log_natCast_nonneg _) hi.le
  · filter_upwards [h, hIndexJ] with i hi hJi
    rw [mul_div_assoc']
    gcongr
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans hi

theorem tendsto_evaluationError_div_lam_sq_J (C : ℝ) (k H : ℕ) (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => evaluationError C k (ρ i) H / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
  have hIndexJ := R.hIndexJ.mono_left R.hU
  obtain ⟨q, hq⟩ := exists_limit_range_div_lam h
  have h₁ : Tendsto (fun i => Real.log (2 * H) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hIndexJ).const_mul (Real.log (2 * H))
  have h₂ : Tendsto (fun i => Real.log (2 * k * ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have h' : ∀ᶠ i in (R.U : Filter ℕ), ((2 * k * ρ i : ℕ) : ℝ) ≤ 2 * k * c * S.lam i :=
      h.mono fun i hi => by
        push_cast
        rw [mul_assoc _ c]
        gcongr
    simpa using tendsto_log_range_div_J h'
  have lim := ((hq.pow 2).const_mul (C * k ^ 3)).mul h₁ |>.add (((hq.pow 2).const_mul (C * k ^ 2)).mul h₂)
  rw [mul_zero, mul_zero, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_lam_pos S, hIndexJ.eventually_gt_atTop 0] with i hl hi
  unfold evaluationError
  field_simp

theorem eventually_ceil_mul_lambda_le (S : FinitePlace2 R) (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [(S.tendsto_lambda_atTop.mono_left R.hU).eventually_ge_atTop 1] with i hi
  have h₁ : (1 : ℝ) ≤ S.lam i := by exact_mod_cast hi
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  linarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoundedRoots
