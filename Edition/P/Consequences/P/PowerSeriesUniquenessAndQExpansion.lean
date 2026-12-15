/- Reading edition
Establishes analyticity, derivative formulas and coefficient uniqueness for complex power
series, then extends a periodic holomorphic function’s q-expansion from high imaginary
parts throughout the upper half-plane.
-/

module
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Function.Periodic Filter Topology
open scoped Manifold Nat

theorem has_fpower_series_of_summable {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => a n * z ^ n) :
    HasFPowerSeriesOnBall (fun z => ∑' n, a n * z ^ n) (FormalMultilinearSeries.ofScalars ℂ a) 0
      (ENNReal.ofReal r) := by
  set P := FormalMultilinearSeries.ofScalars ℂ a
  have hRadiusLe : ENNReal.ofReal r ≤ P.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    have hsr : (s : ℝ) < r := by
      have := (ENNReal.lt_ofReal_iff_toReal_lt (by simp)).mp hs
      simpa using this
    refine P.le_radius_of_summable_norm ?_
    have hz : ((s : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Complex.norm_real, abs_of_nonneg s.coe_nonneg] using hsr
    have h1 := (summable_norm_iff.mpr (h _ hz))
    refine h1.congr fun n => ?_
    simp [P, norm_pow, Complex.norm_real, abs_of_nonneg s.coe_nonneg]
  have hpos : 0 < P.radius := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr) hRadiusLe
  have h0 := (P.hasFPowerSeriesOnBall hpos).mono (ENNReal.ofReal_pos.mpr hr) hRadiusLe
  have hsum : P.sum = fun z => ∑' n, a n * z ^ n := by
    funext z
    simp [P, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
  rwa [hsum] at h0

theorem iterated_deriv_tsum_pow_zero {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => a n * z ^ n) (n : ℕ) :
    iteratedDeriv n (fun z => ∑' k, a k * z ^ k) 0 = n ! * a n := by
  have hP := has_fpower_series_of_summable hr h
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hP.factorial_smul 1 n]
  simp [nsmul_eq_mul]

theorem analytic_at_zero_of_summable {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => a n * z ^ n) :
    AnalyticAt ℂ (fun z => ∑' n, a n * z ^ n) 0 :=
  (has_fpower_series_of_summable hr h).analyticAt

theorem summable_mul_zero_pow (a : ℕ → ℂ) : Summable fun n => a n * (0 : ℂ) ^ n :=
  (hasSum_single 0 fun n hn => by simp [zero_pow hn]).summable

theorem coeff_eq_of_has_sum_punctured_ball {b c : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → HasSum (fun n => b n * z ^ n) (f z))
    (hc : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → HasSum (fun n => c n * z ^ n) (f z)) : b = c := by
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → HasSum (fun n => (b - c) n * z ^ n) 0 := by
    intro z hz h0
    simpa [sub_mul] using (hb z hz h0).sub (hc z hz h0)
  have hs : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => (b - c) n * z ^ n := by
    intro z hz
    by_cases h0 : z = 0
    · rw [h0]
      exact summable_mul_zero_pow _
    · exact (hd z hz h0).summable
  have hcont := (analytic_at_zero_of_summable hr hs).continuousAt
  have hNonzero : (fun z => ∑' n, (b - c) n * z ^ n) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
      with z hz h0
    exact (hd z hz h0).tsum_eq
  have hTsumZero : ∑' n, (b - c) n * (0 : ℂ) ^ n = 0 :=
    tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hNonzero.symm)
  have hDenomEq5 : (fun z => ∑' n, (b - c) n * z ^ n) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    by_cases h0 : z = 0
    · rw [h0, hTsumZero]
    · exact (hd z hz h0).tsum_eq
  funext n
  have h1 := iterated_deriv_tsum_pow_zero hr hs n
  rw [hDenomEq5.iteratedDeriv_eq, iteratedDeriv_const] at h1
  split_ifs at h1 with hn
  · subst hn
    simpa [sub_eq_zero] using h1.symm
  · have h2 : (n ! : ℂ) * (b - c) n = 0 := h1.symm
    have h3 := (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast n.factorial_ne_zero)
    simpa [sub_eq_zero] using h3

theorem has_sum_qexp_of_eventually {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} (hG : MDiff G)
    (hper : ∀ τ : ℍ, G (h +ᵥ τ) = G τ) {a : ℕ → ℂ} {Y : ℝ}
    (hY : ∀ τ : ℍ, Y < τ.im → HasSum (fun n => a n * qParam h τ ^ n) (G τ)) (τ : ℍ) :
    HasSum (fun n => a n * qParam h τ ^ n) (G τ) := by
  set f : ℂ → ℂ := G ∘ ofComplex with hF4
  have hf : Function.Periodic f h := periodic_comp_ofComplex hper
  set Y' := max Y 0
  set r := Real.exp (-2 * Real.pi * Y' / h) with hrDef2
  have hr : 0 < r := Real.exp_pos _
  have hPreimageExists : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 →
      ∃ τ' : ℍ, Y < τ'.im ∧ (τ' : ℂ) = invQParam h z ∧ qParam h τ' = z := by
    intro z hz h0
    have hz' : ‖z‖ < r := by simpa using hz
    have hImPos11 : Y' < (invQParam h z).im := by
      rw [im_invQParam, hrDef2] at *
      have hLogNormLt : Real.log ‖z‖ < -2 * Real.pi * Y' / h := by
        rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h0)]
        exact hz'
      have hpi := Real.pi_pos
      rw [lt_div_iff₀ hh] at hLogNormLt
      have : -h / (2 * Real.pi) * Real.log ‖z‖ = -(h * Real.log ‖z‖) / (2 * Real.pi) := by ring
      rw [this, lt_div_iff₀ (by positivity)]
      nlinarith
    have hpos : 0 < (invQParam h z).im := lt_of_le_of_lt (le_max_right _ _) hImPos11
    exact ⟨⟨_, hpos⟩, lt_of_le_of_lt (le_max_left _ _) hImPos11, rfl, qParam_right_inv hh.ne' h0⟩
  have hS : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => a n * z ^ n := by
    intro z hz
    by_cases h0 : z = 0
    · rw [h0]
      exact summable_mul_zero_pow _
    · obtain ⟨τ', hτ', -, hq⟩ := hPreimageExists z hz h0
      simpa [hq] using (hY τ' hτ').summable
  set S : ℂ → ℂ := fun z => ∑' n, a n * z ^ n
  have hSAnalytic : AnalyticAt ℂ S 0 := analytic_at_zero_of_summable hr hS
  have hNonzero : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → cuspFunction h f z = S z := by
    intro z hz h0
    obtain ⟨τ', hτ', hinv, hq⟩ := hPreimageExists z hz h0
    rw [cuspFunction_eq_of_nonzero _ _ h0, hF4, Function.comp_apply, ← hinv, ofComplex_apply]
    simpa [S, hq] using (hY τ' hτ').tsum_eq.symm
  have hCuspEventuallyEq : cuspFunction h f =ᶠ[𝓝[≠] 0] S := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
      with z hz h0
    exact hNonzero z hz h0
  have h0 : cuspFunction h f 0 = S 0 := by
    rw [cuspFunction_zero_eq_limUnder_nhds_ne]
    exact ((hSAnalytic.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hCuspEventuallyEq.symm).limUnder_eq
  have hDenomEq5 : cuspFunction h f =ᶠ[𝓝 0] S := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    by_cases hzZero12 : z = 0
    · rw [hzZero12, h0]
    · exact hNonzero z hz hzZero12
  have hdiff : DifferentiableOn ℂ (cuspFunction h f) (Metric.ball 0 1) := by
    intro q hq
    by_cases hqZero16 : q = 0
    · rw [hqZero16]
      exact (hSAnalytic.differentiableAt.congr_of_eventuallyEq hDenomEq5).differentiableWithinAt
    · have hQNormLt : ‖q‖ < 1 := by simpa using hq
      have hImPos11 := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh hQNormLt hqZero16
      have hfd : DifferentiableAt   ℂ f (invQParam h q) :=
        (mdifferentiable_iff.mp     hG _ hImPos11).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hImPos11)
      have := differentiableAt_cuspFunction hh.ne' hf hfd
      rw [qParam_right_inv hh.ne'   hqZero16] at this
      exact this.differentiableWithinAt
  have hmem : qParam h τ ∈ Metric.ball (0 : ℂ) 1 := by
    simpa using norm_qParam_lt_one hh τ.im_pos
  have hT := Complex.hasSum_taylorSeries_on_ball hdiff hmem
  rw [eq_cuspFunction hh.ne' hf, hF4, Function.comp_apply, ofComplex_apply] at hT
  refine hT.congr_fun fun n => ?_
  rw [hDenomEq5.iteratedDeriv_eq, iterated_deriv_tsum_pow_zero hr hS, sub_zero, smul_eq_mul, smul_eq_mul]
  have : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

end ArithmeticResults
