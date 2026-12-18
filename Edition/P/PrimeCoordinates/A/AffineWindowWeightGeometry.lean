/- Reading edition
For B.m = logMeasure p, WindowParams p η l, d ≠ 0, computes affine B.F distances and
norms plus a √(windowLogWidth η) bound, and splits k * γ into admissible weights.
-/

module

public import P.PrimeCoordinates.P.ProjectiveInterpolationOrthogonality

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveLifts
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {η l : ℝ}

theorem window_indicator_of_mem {μ : ℝ} (hμ : μ ∈ scaleWindow η l) : windowIndicator η l μ = 1 := Set.indicator_of_mem hμ _
theorem window_indicator_of_not_mem {μ : ℝ} (hμ : μ ∉ scaleWindow η l) : windowIndicator η l μ = 0 := Set.indicator_of_notMem hμ _
omit [Fact p.Prime] in
theorem lo_pos (h : WindowParams p η l) : 0 < lo η l := mul_pos (by linarith [h.two_le_l]) (by linarith [h.eta_lt_quarter])
omit [Fact p.Prime] in
theorem upperWindow_eq_lo_mul_exp_windowLogWidth (h : WindowParams p η l) : upperWindow η l = lo η l * Real.exp (windowLogWidth η) := by
  have : 0 < 1 - η / 4 := by linarith [h.eta_lt_quarter]
  rw [windowLogWidth, Real.exp_log (div_pos (by linarith [h.eta_pos]) this), upperWindow, lo, mul_assoc, mul_div_cancel₀ _ this.ne']

section Dist
variable (B : TransportedFamily p M) (hm : B.m = logMeasure p) (h : WindowParams p η l) {d : CoordSpace p} (hd : d ≠ 0) {a a' : ℝ → ℝ≥0}
  (ha : isAdmissibleWeight p a) (ha' : isAdmissibleWeight p a')
private theorem ae_mem_Ico_one_prime2 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.measure_compl_support_eq_zero
private theorem integrable_pow_mul_window_indicator (n : ℕ) : Integrable (fun μ => μ ^ n * (windowIndicator η l μ : ℝ)) B.m := by
  refine Integrable.of_bound (C := p ^ n) (Measurable.aestronglyMeasurable
    ((measurable_id.pow_const n).mul (measurable_coe_nnreal_real.comp (window_indicator_admissible (p := p) η l).1))) ?_
  filter_upwards [ae_mem_Ico_one_prime2 B] with μ hμ
  have h0 : 0 ≤ μ := zero_le_one.trans hμ.1
  by_cases hw : μ ∈ scaleWindow η l
  · simpa [window_indicator_of_mem hw, abs_of_nonneg h0] using pow_le_pow_left₀ h0 hμ.2.le n
  · simp [window_indicator_of_not_mem hw]
include hm h hd ha ha'
theorem dist_sq_of_affine_window_diff (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * windowIndicator η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * windowLogWidth η + 2 * A * b * (upperWindow η l - lo η l) + b ^ 2 * ((upperWindow η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨i₀, i₁, i₂⟩ := h.window_indicator_moments
  have n₀ : Integrable (fun μ => (windowIndicator η l μ : ℝ)) B.m := by simpa using integrable_pow_mul_window_indicator (η := η) (l := l) B 0
  have n₁ : Integrable (fun μ => μ * (windowIndicator η l μ : ℝ)) B.m := by simpa using integrable_pow_mul_window_indicator (η := η) (l := l) B 1
  rw [dist_F_sq_eq_integral_sq_sub B ha ha' hd, ← i₀, ← i₁, ← i₂, ← hm, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (n₀.const_mul _) (n₁.const_mul _)]
  refine Eq.trans (integral_congr_ae ?_)
    (integral_add ((n₀.const_mul _).add (n₁.const_mul _)) ((integrable_pow_mul_window_indicator B 2).const_mul _))
  filter_upwards [ae_mem_Ico_one_prime2 B] with μ hμ
  rw [e μ hμ]
  by_cases hw : μ ∈ scaleWindow η l
  · rw [window_indicator_of_mem hw, NNReal.coe_one]
    ring
  · simp [window_indicator_of_not_mem hw]
omit ha' in
theorem norm_sq_of_affine_window (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * windowIndicator η l μ) :
    norm2 (B.F a d) ^ 2 = A ^ 2 * windowLogWidth η + 2 * A * b * (upperWindow η l - lo η l) + b ^ 2 * ((upperWindow η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [norm2, ← F_zero_weight B hd]
  exact dist_sq_of_affine_window_diff B hm h hd ha zero_weight_admissible A b fun μ hμ => by simpa using e μ hμ
theorem dist_F_le_mul_sqrt_windowLogWidth {c : ℝ} (hc : 0 ≤ c) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * windowIndicator η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(windowLogWidth η) := by
  have n₀ : Integrable (fun μ => (windowIndicator η l μ : ℝ)) B.m := by simpa using integrable_pow_mul_window_indicator (η := η) (l := l) B 0
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_F_sq_eq_integral_sq_sub B ha ha' hd, ← h.window_indicator_moments.1, ← hm, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (n₀.const_mul _) ?_
  filter_upwards [ae_mem_Ico_one_prime2 B] with μ hμ
  refine (sq_le_sq.2 ((e μ hμ).trans (le_abs_self _))).trans_eq ?_
  by_cases hw : μ ∈ scaleWindow η l
  · simp [window_indicator_of_mem hw]
  · simp [window_indicator_of_not_mem hw]
end Dist

def scaledWeightExcess (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def supportIdentityWeight (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem scaled_weight_excess_admissible (hγ : isAdmissibleWeight p γ) (k : ℕ) : isAdmissibleWeight p (scaledWeightExcess k γ) := (hγ.smul k).sub2 measurable_real_toNNReal
theorem support_identity_weight_admissible (hγ : isAdmissibleWeight p γ) : isAdmissibleWeight p (supportIdentityWeight γ) :=
  isAdmissibleWeight.id2.indicator3 (hγ.1 (measurableSet_singleton 0).compl)
theorem split_weights_of_zero (h : γ μ = 0) : scaledWeightExcess k γ μ = 0 ∧ supportIdentityWeight γ μ = 0 := by simp [scaledWeightExcess, supportIdentityWeight, h]
theorem split_weights_of_double_le (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (scaledWeightExcess k γ μ : ℝ) = k * γ μ - μ ∧ (supportIdentityWeight γ μ : ℝ) = μ := by
  have ne : γ μ ≠ 0 := fun e => by rw [e] at h; simp at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)
  rw [scaledWeightExcess, NNReal.coe_sub le, supportIdentityWeight, Set.indicator_of_mem (show μ ∈ {μ | γ μ ≠ 0} from ne),
    Real.coe_toNNReal _ h0.le]
  exact ⟨by push_cast; rfl, rfl⟩

end AuxiliaryTheory.PrimeCoordinates.ProjectiveLifts
