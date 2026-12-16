/- Reading edition
Evaluates the integral of squared affine functions times a window indicator, which gives
closed-form distances and norms for embedded weights. It also bounds distances under
pointwise control and splits weights into excess and support parts.
-/

module

public import P.PrimeCoordinates.F.FibreInterpolationOrthogonalPairsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveGram
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {η l : ℝ}

theorem window_indicator_of_mem {μ : ℝ} (hμ : μ ∈ joinShiftedUnit η l) : windowIndicator η l μ = 1 := by simp [windowIndicator, hμ]

theorem window_indicator_of_not_mem {μ : ℝ} (hμ : μ ∉ joinShiftedUnit η l) : windowIndicator η l μ = 0 := by simp [windowIndicator, hμ]

omit [Fact p.Prime] in
theorem lo_pos (h : WindowParameterBounds p η l) : 0 < lo η l := mul_pos (by linarith [h.routing_lower_bound]) (by linarith [h.eta_lt_quarter])

omit [Fact p.Prime] in
theorem upper_scale_eq_lo_mul_exp_variance (h : WindowParameterBounds p η l) : upperWindow η l = lo η l * Real.exp (dyadicScale η) := by
  have h1 : 0 < 1 - η / 4 := by linarith [h.eta_lt_quarter]
  rw [dyadicScale, Real.exp_log (div_pos (by linarith [h.hEtaNonneg3]) h1), lo, upperWindow, mul_assoc,
    mul_div_cancel₀ _ h1.ne']

section Dist
variable (B : TransportedFamily p M) (hm : B.m = logMeasure p) (h : WindowParameterBounds p η l) {d : CoordSpace p} (hd : d ≠ 0)
  {a a' : ℝ → ℝ≥0} (ha : isAdmissibleWeight p a) (ha' : isAdmissibleWeight p a')
private theorem ae_mem_Ico_one_prime2 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.measure_compl_support_eq_zero

private theorem windowIndicator_sq_eq (μ : ℝ) : (windowIndicator η l μ : ℝ) ^ 2 = windowIndicator η l μ := by
  by_cases w : μ ∈ joinShiftedUnit η l <;> simp [windowIndicator, w]

private theorem integrable_const_mul_pow_window (n : ℕ) (c : ℝ) :
    Integrable (fun μ => c * (μ ^ n * (windowIndicator η l μ : ℝ))) B.m := by
  refine Integrable.const_mul ?_ c
  convert ((continuous_pow n).integrableOn_Icc.mono_set (Set.Ioo_subset_Icc_self : joinShiftedUnit η l ⊆ _)
    |>.integrable_indicator (measurableSet_Ioo : MeasurableSet (joinShiftedUnit η l))) using 1
  · funext μ; by_cases w : μ ∈ joinShiftedUnit η l <;> simp_all [windowIndicator, joinShiftedUnit]
  · infer_instance

include hm h in
private theorem integral_sq_affine_window (f : ℝ → ℝ) (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = (A + b * μ) * windowIndicator η l μ) :
    ∫ μ, f μ ^ 2 ∂B.m =
      A ^ 2 * dyadicScale η + 2 * A * b * (upperWindow η l - lo η l) + b ^ 2 * ((upperWindow η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨h0, h1, h2⟩ := hm ▸ h.window_indicator_moments
  have : ∫ μ, f μ ^ 2 ∂B.m = ∫ μ, A ^ 2 * (μ ^ 0 * (windowIndicator η l μ : ℝ))
      + 2 * A * b * (μ ^ 1 * windowIndicator η l μ) + b ^ 2 * (μ ^ 2 * windowIndicator η l μ) ∂B.m :=
    integral_congr_ae ((ae_mem_Ico_one_prime2 B).mono fun μ hμ => by
      dsimp only; rw [e μ hμ, mul_pow, windowIndicator_sq_eq]; ring)
  rw [this, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [pow_zero, one_mul, pow_one, h0, h1, h2]
  all_goals first
    | exact integrable_const_mul_pow_window B _ _ | exact (integrable_const_mul_pow_window B _ _).add (integrable_const_mul_pow_window B _ _)

include hm h hd ha ha'
theorem dist_sq_of_affine_window_diff (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * windowIndicator η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * dyadicScale η + 2 * A * b * (upperWindow η l - lo η l) + b ^ 2 * ((upperWindow η l ^ 2 - lo η l ^ 2) / 2) :=
  (dist_F_sq_eq_integral_sq_sub B ha ha' hd).trans (integral_sq_affine_window B hm h _ A b e)

omit ha' in
theorem norm_sq_of_affine_window (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * windowIndicator η l μ) :
    norm2 (B.F a d) ^ 2 =
      A ^ 2 * dyadicScale η + 2 * A * b * (upperWindow η l - lo η l) + b ^ 2 * ((upperWindow η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [← inner_self, B.gram_F_F_same ha ha hd, ← integral_sq_affine_window B hm h _ A b e]
  simp only [sq]

theorem dist_embed_le_sqrt_sum {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * windowIndicator η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(dyadicScale η) := by
  have key : dist (B.F a d) (B.F a' d) ^ 2 ≤ c ^ 2 * dyadicScale η := by
    rw [dist_F_sq_eq_integral_sq_sub B ha ha' hd, ← h.window_indicator_moments.1, ← hm, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (by simpa using integrable_const_mul_pow_window (η := η) (l := l) B 0 (c ^ 2))
      ((ae_mem_Ico_one_prime2 B).mono fun μ hμ => ?_)
    dsimp only
    rw [← windowIndicator_sq_eq, ← mul_pow, ← sq_abs ((a μ : ℝ) - a' μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (e μ hμ) 2
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end Dist

def scaledWeightExcess (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def supportIdentityWeight (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem scaled_weight_excess_admissible (hγ : isAdmissibleWeight p γ) (k : ℕ) : isAdmissibleWeight p (scaledWeightExcess k γ) :=
  ((isAdmissibleWeight.const (k : ℝ≥0)).mul hγ).sub2 measurable_real_toNNReal

theorem support_identity_weight_admissible (hγ : isAdmissibleWeight p γ) : isAdmissibleWeight p (supportIdentityWeight γ) :=
  isAdmissibleWeight.id2.indicator3 (hγ.1 (measurableSet_singleton 0).compl)

theorem split_weights_of_zero (h : γ μ = 0) : scaledWeightExcess k γ μ = 0 ∧ supportIdentityWeight γ μ = 0 := by
  simp [scaledWeightExcess, supportIdentityWeight, h]

theorem split_weights_of_double_le (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (scaledWeightExcess k γ μ : ℝ) = k * γ μ - μ ∧ (supportIdentityWeight γ μ : ℝ) = μ := by
  have hγ : γ μ ≠ 0 := fun e => by simp [e] at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := by rw [Real.toNNReal_le_iff_le_coe]; push_cast; linarith
  exact ⟨by simp [scaledWeightExcess, NNReal.coe_sub le, h0.le], by simp [supportIdentityWeight, hγ, h0.le]⟩

end AuxiliaryTheory.PrimeCoordinates.ProjectiveGram
