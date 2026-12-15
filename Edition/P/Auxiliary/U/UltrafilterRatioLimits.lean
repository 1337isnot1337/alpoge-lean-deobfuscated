/- Reading edition
Proves limit rules for ratios f(i)/J(i) along an ultrafilter. These cover exact multiples,
perturbations by bounded error, eventual lower bounds from positive logarithmic growth,
and monotonicity of batched box representability.
-/

module
public import P.Auxiliary.T.TotalVariationAndBoxLawLemmas

@[expose] public section

open Filter Topology

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.RatioLimits
open GrowthScale
variable {R : GrowthScale}

theorem tendsto_div_of_eq_mul {f : ℕ → ℝ} {t : ℝ} (h : ∀ i, f i = t * R.J i) :
    Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_scale_atTop.eventually_gt_atTop 0] with i hIndexJ
  rw [h, mul_div_cancel_right₀ _ hIndexJ.ne']

theorem tendsto_div_of_abs_sub_le {f g : ℕ → ℝ} {t C : ℝ} (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (h : ∀ᶠ i in (R.U : Filter ℕ), |f i - g i| ≤ C) : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  have h0 : Tendsto (fun i => (f i - g i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_scale_atTop)
    filter_upwards [h, tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hIndexJ]
    exact div_le_div_of_nonneg_right hi hIndexJ.le
  have hs := hg.add h0
  rw [add_zero] at hs
  exact hs.congr fun i => by ring

theorem eventually_two_le_of_log_ratio_tendsto_pos {u : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 t)) : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds ht)] with i hi
  by_contra hlt
  rcases (show u i = 0 ∨ u i = 1 by omega) with h0 | h0 <;> simp [h0] at hi

theorem batched_box_rep_constant_lift_mono {u v : ℕ → ℕ} (hWitness : R.ExpBounded (constantLift v)) (h : ∀ i, u i ≤ v i) : R.ExpBounded (constantLift u) := by
  obtain ⟨C, hC⟩ := hWitness
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa [constantLift] using (Nat.cast_le (α := ℝ)).2 (h i)

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.RatioLimits
