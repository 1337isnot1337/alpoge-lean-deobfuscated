/- Reading edition
Bounds polynomial evaluations in Puiseux coordinates and uses meromorphic pullbacks at
every cusp to establish regularity of a holomorphic function.
-/

import P.GeometricBounds.N.NormalizedPolynomialDistanceBounds
import P.GeometricBounds.C.CompactPreimageAndCuspGlobalBounds
import P.GeometricBounds.M.MeromorphicPowerBoundsAndLogGrowth

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CuspRegularityAndGrowth
open Hyperbolic2 (ComplexVec normSq2)

theorem eventually_eval_puiseux_bound (Δ : MvPolynomial (Fin 1) ℂ) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {e : ℕ} (he : 0 < e) :
    ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖MvPolynomial.eval (fun _ => puiseuxCoord b e s) Δ‖ ≤
      c * ‖s‖ * (1 + ‖puiseuxCoord b e s‖ ^ 2) ^ (Δ.totalDegree + 1) := by
  cases b with
  | none =>
    obtain ⟨C, hC, h⟩ := exists_pos_norm_eval_le Δ
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)]
      with s hs hs₁
    have hs₀ : 0 < ‖s‖ := norm_pos_iff.2 hs
    have h₁ : 1 ≤ ‖s‖ * ‖puiseuxCoord none e s‖ := by
      change 1 ≤ ‖s‖ * ‖(s ^ e)⁻¹‖
      rw [norm_inv, norm_pow, ← div_eq_mul_inv, one_le_div (pow_pos hs₀ e)]
      exact pow_le_of_le_one hs₀.le (mem_closedBall_zero_iff.1 hs₁) he.ne'
    have h₂ : 1 ≤ ‖s‖ * (1 + ‖puiseuxCoord none e s‖ ^ 2) :=
      h₁.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖puiseuxCoord none e s‖ - 1)]) hs₀.le)
    have h₃ := h fun _ => puiseuxCoord none e s
    rw [CurveData3.sum_norm_sq_fin_one] at h₃
    refine h₃.trans ?_
    calc _ = C * (1 + ‖puiseuxCoord none e s‖ ^ 2) ^ Δ.totalDegree * 1 := (mul_one _).symm
      _ ≤ C * (1 + ‖puiseuxCoord none e s‖ ^ 2) ^ Δ.totalDegree * (‖s‖ * (1 + ‖puiseuxCoord none e s‖ ^ 2)) := by gcongr
      _ = _ := by ring
  | some c =>
    have hd : DifferentiableAt ℂ (fun s : ℂ => MvPolynomial.eval (fun _ => c + s ^ e) Δ) 0 :=
      (differentiable_mv_polynomial_eval2 Δ _).comp 0 (f := fun (s : ℂ) (_ : Fin 1) => c + s ^ e) (by fun_prop)
    obtain ⟨C, hC, h⟩ := hd.isBigO_sub.exists_pos
    refine ⟨C, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h.bound] with s hs
    simp only [zero_pow he.ne', add_zero, hb c rfl, sub_zero] at hs
    refine hs.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ?_))
    exact le_add_of_nonneg_right (by positivity)

theorem regular_of_meromorphicAt_cusps (sh : BranchedDomainBasicProperties) {X : Type} [TopologicalSpace X] {C : BranchedDomain X 1}
    (hC : C.IsFiniteCover) {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (h : C.HasCuspCharts β e σ r) {f : X → ℂ} (hf : C.IsRegularAlong f) (hm : ∀ i, MeromorphicAt (f ∘ σ i) 0) : C.IsRegularFunction f := by
  obtain ⟨N, hN⟩ := (eventually_all.2 fun i => eventually_pow_norm_bound_of_meromorphic (hm i)).exists
  have hp : ContinuousOn C.p C.Ω := (sh 1 X C hC).1
  have hρ : Continuous (normalizedEvalNorm C.Δ) :=
    (differentiable_mv_polynomial_eval2 C.Δ).continuous.norm.div ((continuous_const.add continuous_sum_norm_sq4).pow _)
      fun ξ => (pow_pos (one_add_sum_norm_sq_pos ξ) _).ne'
  have hG : ContinuousOn (fun x => normalizedEvalNorm C.Δ (C.p x) ^ N * ‖f x‖) C.Ω :=
    ((hρ.comp_continuousOn hp).pow N).mul ((sh 1 X C hC).2.2.2.2.2.1 f hf).norm
  obtain ⟨c, hc⟩ := CurveData3.exists_upper_bound_of_cusp_bounds sh hC h hG fun i => by
    obtain ⟨he, hβ, -⟩ := h.2.2.1 i
    obtain ⟨a, ha⟩ := eventually_eval_puiseux_bound C.Δ hβ he
    obtain ⟨b, hb⟩ := hN i
    refine ⟨|a| ^ N * b, ?_⟩
    filter_upwards [ha, hb, CurveData3.punctured_root_disc_mem_nhds_ne_zero he h.1] with s hsa hEventual8 hs
    have h₁ : normalizedEvalNorm C.Δ (C.p (σ i s)) ≤ |a| * ‖s‖ := by
      rw [CurveData3.proj_section_eq_branch_map h i hs, normalizedEvalNorm, div_le_iff₀ (pow_pos (one_add_sum_norm_sq_pos _) _), CurveData3.sum_norm_sq_fin_one]
      refine hsa.trans ?_
      gcongr
      exact le_abs_self a
    calc _ ≤ (|a| * ‖s‖) ^ N * ‖f (σ i s)‖ := by
          gcongr
          exact normalized_eval_norm_nonneg _ _
      _ = |a| ^ N * (‖s‖ ^ N * ‖(f ∘ σ i) s‖) := by rw [mul_pow, mul_assoc, Function.comp_apply]
      _ ≤ _ := by gcongr
  exact regular_of_distance_ratio_bound hf hc

end ArithmeticCore.MilnorWood2.ChartCover2.CuspRegularityAndGrowth
