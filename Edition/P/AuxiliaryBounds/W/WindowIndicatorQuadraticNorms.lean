/- Reading edition
Computes squared norms and distances of profiles that are affine times a window indicator
via explicit integrals, and introduces measurable excess and support identity weights with
their pointwise values.
-/

module

public import P.AuxiliaryBounds.P.ProjectiveFibreInterpolationLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Pigeonhole2
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {η l : ℝ}

theorem window_indicator_eq_one_of_mem {μ : ℝ} (hμ : μ ∈ joinShiftedUnit η l) : windowWeight η l μ = 1 := by simp [windowWeight, hμ]

theorem window_indicator_eq_zero_of_not_mem {μ : ℝ} (hμ : μ ∉ joinShiftedUnit η l) : windowWeight η l μ = 0 := by simp [windowWeight, hμ]

omit [Fact p.Prime] in
theorem lo_pos (h : WindowBounds p η l) : 0 < lo η l := mul_pos (by linarith [h.one_le_l]) (by linarith [h.hComponent9])

omit [Fact p.Prime] in
theorem hi_eq_lo_mul_exp_dyadic_scale (h : WindowBounds p η l) : hi2 η l = lo η l * Real.exp (logWindowWidth η) := by
  have h1 : 0 < 1 - η / 4 := by linarith [h.hComponent9]
  rw [logWindowWidth, Real.exp_log (div_pos (by linarith [h.hEtaPos]) h1), lo, hi2, mul_assoc,
    mul_div_cancel₀ _ h1.ne']

section Dist
variable (B : TransportedFamily p M) (hm : B.m = logMeasure p) (h : WindowBounds p η l) {d : CoordSpace p} (hd : d ≠ 0)
  {a a' : ℝ → ℝ≥0} (ha : isAdmissibleWeight p a) (ha' : isAdmissibleWeight p a')
private theorem ae_mem_ico_one_prime : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.measure_compl_support_eq_zero

private theorem window_indicator_sq (μ : ℝ) : (windowWeight η l μ : ℝ) ^ 2 = windowWeight η l μ := by
  by_cases w : μ ∈ joinShiftedUnit η l <;> simp [windowWeight, w]

private theorem integrable_const_mul_pow_window_indicator (n : ℕ) (c : ℝ) :
    Integrable (fun μ => c * (μ ^ n * (windowWeight η l μ : ℝ))) B.m := by
  refine Integrable.const_mul ?_ c
  convert ((continuous_pow n).integrableOn_Icc.mono_set (Set.Ioo_subset_Icc_self : joinShiftedUnit η l ⊆ _)
    |>.integrable_indicator (measurableSet_Ioo : MeasurableSet (joinShiftedUnit η l))) using 1
  · funext μ; by_cases w : μ ∈ joinShiftedUnit η l <;> simp_all [windowWeight, joinShiftedUnit]
  · infer_instance

include hm h in
private theorem integral_sq_affine_window2 (f : ℝ → ℝ) (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = (A + b * μ) * windowWeight η l μ) :
    ∫ μ, f μ ^ 2 ∂B.m =
      A ^ 2 * logWindowWidth η + 2 * A * b * (hi2 η l - lo η l) + b ^ 2 * ((hi2 η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨h0, h1, h2⟩ := hm ▸ h.integral_window_indicator
  have : ∫ μ, f μ ^ 2 ∂B.m = ∫ μ, A ^ 2 * (μ ^ 0 * (windowWeight η l μ : ℝ))
      + 2 * A * b * (μ ^ 1 * windowWeight η l μ) + b ^ 2 * (μ ^ 2 * windowWeight η l μ) ∂B.m :=
    integral_congr_ae ((ae_mem_ico_one_prime B).mono fun μ hμ => by
      dsimp only; rw [e μ hμ, mul_pow, window_indicator_sq]; ring)
  rw [this, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [pow_zero, one_mul, pow_one, h0, h1, h2]
  all_goals first
    | exact integrable_const_mul_pow_window_indicator B _ _ | exact (integrable_const_mul_pow_window_indicator B _ _).add (integrable_const_mul_pow_window_indicator B _ _)

include hm h hd ha ha'
theorem dist_sq_of_affine_window_difference (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * windowWeight η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * logWindowWidth η + 2 * A * b * (hi2 η l - lo η l) + b ^ 2 * ((hi2 η l ^ 2 - lo η l ^ 2) / 2) :=
  (dist_sq_eq_integral_sq_sub B ha ha' hd).trans (integral_sq_affine_window2 B hm h _ A b e)

omit ha' in
theorem norm_sq_of_affine_window_weight (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * windowWeight η l μ) :
    norm2 (B.F a d) ^ 2 =
      A ^ 2 * logWindowWidth η + 2 * A * b * (hi2 η l - lo η l) + b ^ 2 * ((hi2 η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [← inner_self, B.gram_F_F_same ha ha hd, ← integral_sq_affine_window2 B hm h _ A b e]
  simp only [sq]

theorem dist_embed_le_sqrt_sum {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * windowWeight η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(logWindowWidth η) := by
  have key : dist (B.F a d) (B.F a' d) ^ 2 ≤ c ^ 2 * logWindowWidth η := by
    rw [dist_sq_eq_integral_sq_sub B ha ha' hd, ← h.integral_window_indicator.1, ← hm, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (by simpa using integrable_const_mul_pow_window_indicator (η := η) (l := l) B 0 (c ^ 2))
      ((ae_mem_ico_one_prime B).mono fun μ hμ => ?_)
    dsimp only
    rw [← window_indicator_sq, ← mul_pow, ← sq_abs ((a μ : ℝ) - a' μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (e μ hμ) 2
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end Dist

def scaledWeightSubId (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def supportRestrictedId (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem scaled_weight_sub_id_admissible (hγ : isAdmissibleWeight p γ) (k : ℕ) : isAdmissibleWeight p (scaledWeightSubId k γ) :=
  ((isAdmissibleWeight.const (k : ℝ≥0)).mul hγ).sub2 measurable_real_toNNReal

theorem support_restricted_id_admissible (hγ : isAdmissibleWeight p γ) : isAdmissibleWeight p (supportRestrictedId γ) :=
  isAdmissibleWeight.id2.indicator3 (hγ.1 (measurableSet_singleton 0).compl)

theorem both_weights_eq_zero_of_weight_eq_zero (h : γ μ = 0) : scaledWeightSubId k γ μ = 0 ∧ supportRestrictedId γ μ = 0 := by
  simp [scaledWeightSubId, supportRestrictedId, h]

theorem weight_formulas_of_two_mul_le (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (scaledWeightSubId k γ μ : ℝ) = k * γ μ - μ ∧ (supportRestrictedId γ μ : ℝ) = μ := by
  have hγ : γ μ ≠ 0 := fun e => by simp [e] at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := by rw [Real.toNNReal_le_iff_le_coe]; push_cast; linarith
  exact ⟨by simp [scaledWeightSubId, NNReal.coe_sub le, h0.le], by simp [supportRestrictedId, hγ, h0.le]⟩

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Pigeonhole2
