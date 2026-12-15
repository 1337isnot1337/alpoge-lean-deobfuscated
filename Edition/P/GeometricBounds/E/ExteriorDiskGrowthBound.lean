/- Reading edition
Bounds a rational damping factor on the unit circle, applies the exterior maximum estimate
to damped powers of a locally analytic sum of squared moduli, and extracts the polynomial
exterior growth bound by taking roots.
-/

import P.GeometricBounds.E.ExteriorMaximumAndPowerRootTrick
import P.GeometricBounds.L.LocalMaximumOfSquareSumWeights
import P.GeometricBounds.R.RationalCutoffDecayEstimates

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace WeightAnalysis

variable {T : Finset ℂ} {u : ℂ → ℝ}

private theorem continuous_at_sum_norm_sq {k : ℕ} {f : Fin k → ℂ → ℂ} {s : ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) s) :
    ContinuousAt (exists_lattice_matrix_factorization f) s :=
  tendsto_finsetSum Finset.univ fun i _ => ((hf i).continuousAt.norm).tendsto.pow 2

private theorem damping_norm_sq_le_on_unit_circle {N : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖rationalCutoff T N z‖ ^ 2 ≤ (∏ t ∈ T, (1 + ‖t‖)) ^ 2 := by
  rw [rationalCutoff, norm_div, norm_pow, hz, one_pow, div_one, norm_prod]
  gcongr with t ht
  exact (norm_sub_le _ _).trans (by rw [hz])

private theorem pow_mul_damping_norm_sq_le {m : ℕ} {b C : ℝ} (hT : ∀ s ∈ T, 1 < ‖s‖)
    (hloc : ∀ s ∉ T, ∃ (k : ℕ) (f : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) s) ∧ ∀ᶠ z in 𝓝 s, u z = exists_lattice_matrix_factorization f z)
    (hnn : ∀ s ∉ T, 0 ≤ u s) (hC : ∀ s ∉ T, u s ≤ C * (1 + ‖s‖ ^ 2) ^ m) (hbNonneg6 : 0 ≤ b)
    (hb : ∀ s, ‖s‖ = 1 → u s ≤ b) (k : ℕ) {s : ℂ} (hs : 1 ≤ ‖s‖) :
    u s ^ k * ‖rationalCutoff T (m * k) s‖ ^ 2 ≤ b ^ k * (∏ t ∈ T, (1 + ‖t‖)) ^ 2 := by
  have hcont : ∀ z ∉ T, ContinuousAt (fun z => u z ^ k) z := fun z hz => by
    obtain ⟨r, f, hf, he⟩ := hloc z hz
    exact ((continuous_at_sum_norm_sq hf).congr (he.mono fun _ h => h.symm)).pow k
  have hUPowBound : ∀ z ∉ T, |u z ^ k| ≤ C ^ k * (1 + ‖z‖ ^ 2) ^ (m * k) := fun z hz => by
    rw [abs_of_nonneg (pow_nonneg (hnn z hz) k), pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (hnn z hz) (hC z hz) k
  refine le_of_exterior_local_max_const (v := fun z => u z ^ k * ‖rationalCutoff T (m * k) z‖ ^ 2) (by positivity)
    (continuousOn_weight_mul_cutoff_sq hcont hUPowBound) (tendsto_weight_mul_cutoff_sq_cobounded hUPowBound) ?_ ?_ hs
  · intro z hz hpos hmax
    have hzNotMem8 : z ∉ T := fun h => by
      simp [rationalCutoff, Finset.prod_eq_zero h (sub_self z)] at hpos
    obtain ⟨r, f, hf, he⟩ := hloc z hzNotMem8
    have hzNeZero : z ≠ 0 := fun h => by
      rw [h, norm_zero] at hz
      exact absurd hz (by norm_num)
    exact eventually_const_of_isLocalMax (k := k) hf (analyticAt_rationalCutoff hzNeZero) (he.mono fun y hy => by rw [hy]) hpos hmax
  · intro z hz
    have hzNotMem8 : z ∉ T := fun h => (hT z h).ne' hz
    exact mul_le_mul (pow_le_pow_left₀ (hnn z hzNotMem8) (hb z hz) k) (damping_norm_sq_le_on_unit_circle hz) (by positivity)
      (by positivity)

end WeightAnalysis

open WeightAnalysis in
theorem exterior_circle_growth_bound : ExteriorDiscGrowthBound := by
  intro T u m b C hT hloc hC hb s hs h1
  have hnn : ∀ z ∉ T, 0 ≤ u z := fun z hz => by
    obtain ⟨r, f, -, he⟩ := hloc z hz
    rw [he.self_of_nhds]
    exact sum_norm_sq_nonneg19 _
  have hbNonneg6 : 0 ≤ b := (hnn 1 fun h => by simpa using hT 1 h).trans (hb 1 norm_one)
  have hP : 0 < ‖∏ t ∈ T, (s - t)‖ :=
    norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun t ht => sub_ne_zero.2 fun h => hs (h ▸ ht))
  have hs0 : 0 < ‖s‖ := one_pos.trans_le h1
  refine le_of_pow_le_mul_pow (K := (∏ t ∈ T, (1 + ‖t‖)) ^ 2 * (‖s‖ ^ (T.card + 1)) ^ 2 / ‖∏ t ∈ T, (s - t)‖ ^ 2)
    (by positivity) fun k => ?_
  have h := pow_mul_damping_norm_sq_le hT hloc hnn hC hbNonneg6 hb k h1
  rw [rationalCutoff, norm_div, norm_pow, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine h.trans_eq ?_
  ring

end ArithmeticCore.MilnorWood2.ChartCover2
