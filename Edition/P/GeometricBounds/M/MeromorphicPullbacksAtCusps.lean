/- Reading edition
Shows that holomorphic functions pull back to holomorphic functions on punctured cusp
discs and that regular functions pull back meromorphically at zero.
-/

import P.GeometricBounds.C.CuspNeighborhoodTopologyAndCharts
import P.GeometricBounds.M.MeromorphicPowerBoundsAndLogGrowth

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CuspRegularityAndGrowth
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {C : BranchedDomain X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem differentiableOn_comp_cusp_chart (sh : BranchedDomainBasicProperties) (hC : C.IsFiniteCover) (h : C.HasCuspCharts β e σ r) {f : X → ℂ}
    (hf : C.IsRegularAlong f) (i : Fin k) : DifferentiableOn ℂ (f ∘ σ i) (puncturedRootDisc (e i) r) := by
  intro s₀ hs₀
  obtain ⟨-, -, hσ, hmem⟩ := h.2.2.1 i
  have hD := (CurveData3.is_open_punctured_power_disk (e i) r).mem_nhds hs₀
  obtain ⟨ρ, hρ, τ, hτ, hCurve⟩ := exists_local_section_ball sh hC (hmem s₀ hs₀).1
  have hShProp := (sh 1 X C hC).2.2.2.1 _ τ hτ _ (mem_ball_self hρ)
  rw [hCurve] at hShProp
  have ht : Tendsto (σ i) (𝓝 s₀) (𝓝[C.Ω] (σ i s₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hσ.continuousAt hD, mem_of_superset hD fun s hs => (hmem s hs).1⟩
  have heq : f ∘ σ i =ᶠ[𝓝 s₀] (f ∘ τ) ∘ fun s (_ : Fin 1) => puiseuxCoord (β i) (e i) s := by
    filter_upwards [ht.eventually hShProp, hD] with s hs hD3
    simp only [Function.comp_apply]
    rw [← CurveData3.proj_section_eq_branch_map h i hD3, hs]
  have hDiffAt : DifferentiableAt ℂ (f ∘ τ) fun _ => puiseuxCoord (β i) (e i) s₀ := by
    rw [← CurveData3.proj_section_eq_branch_map h i hs₀]
    exact (hf _ τ hτ).differentiableAt (ball_mem_nhds _ hρ)
  have hp : DifferentiableAt ℂ (fun s (_ : Fin 1) => puiseuxCoord (β i) (e i) s) s₀ :=
    differentiableAt_pi.2 fun _ => CurveData3.differentiable_at_branch_map _ _ hs₀.1
  exact ((hDiffAt.comp s₀ hp).congr_of_eventuallyEq heq).differentiableWithinAt

theorem eventually_bounded_scaled_puiseux (b : Option ℂ) (e : ℕ) :
    ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ (2 * e) * (1 + ‖puiseuxCoord b e s‖ ^ 2) ≤ c := by
  have h₁ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (closedBall_mem_nhds 0 one_pos) fun s hs => by simpa using hs)
  cases b with
  | none =>
    refine ⟨2, ?_⟩
    filter_upwards [h₁, self_mem_nhdsWithin] with s hs hs₀
    have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs₀
    have hp : ‖s‖ ^ (2 * e) ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
    have : ‖s‖ ^ (2 * e) * ‖puiseuxCoord none e s‖ ^ 2 = 1 := by
      simp only [puiseuxCoord, Option.elim, norm_inv, norm_pow]
      rw [mul_comm 2 e, pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ hn), one_pow]
    linarith
  | some b =>
    refine ⟨1 * (1 + (‖b‖ + 1) ^ 2), ?_⟩
    filter_upwards [h₁] with s hs
    have : ‖puiseuxCoord (some b) e s‖ ≤ ‖b‖ + 1 := by
      refine (norm_add_le b (s ^ e)).trans ?_
      rw [norm_pow]
      gcongr
      exact pow_le_one₀ (norm_nonneg _) hs
    gcongr
    exact pow_le_one₀ (norm_nonneg _) hs

theorem meromorphicAt_of_regular_cusp (sh : BranchedDomainBasicProperties) (hC : C.IsFiniteCover) (h : C.HasCuspCharts β e σ r) {f : X → ℂ}
    (hf : C.IsRegularFunction f) (i : Fin k) : MeromorphicAt (f ∘ σ i) 0 := by
  obtain ⟨he, -, -, hmem⟩ := h.2.2.1 i
  have hD := CurveData3.punctured_root_disc_mem_nhds_ne_zero he h.1
  obtain ⟨a, K, hK, hb⟩ := (regular_bound_eventually hf).exists
  obtain ⟨c, hc⟩ := eventually_bounded_scaled_puiseux (β i) (e i)
  set D : ℂ → ℂ := fun s => MvPolynomial.eval (fun _ => puiseuxCoord (β i) (e i) s) C.Δ with hDDef
  have hDMero : MeromorphicAt D 0 := CurveData3.meromorphic_at_eval_puiseux_coord _ _ _
  have hg : MeromorphicAt (fun s => D s ^ a * f (σ i s)) 0 := by
    refine meromorphicAt_of_pow_norm_bound (N := 2 * e i * (a * (C.Δ.totalDegree + 1)))
      (c := K * c ^ (a * (C.Δ.totalDegree + 1))) ?_ ?_
    · filter_upwards [hD] with s hs
      refine DifferentiableAt.mul (DifferentiableAt.pow ?_ a)
        ((differentiableOn_comp_cusp_chart sh hC h hf.1 i).differentiableAt ((CurveData3.is_open_punctured_power_disk _ _).mem_nhds hs))
      exact ((differentiable_mv_polynomial_eval2 C.Δ) _).comp s
        (differentiableAt_pi.2 fun _ => CurveData3.differentiable_at_branch_map _ _ hs.1)
    · filter_upwards [hD, hc] with s hs hcs
      have hx := hb _ (hmem s hs).1
      rw [CurveData3.sum_norm_sq_fin_one, CurveData3.proj_section_eq_branch_map h i hs] at hx
      calc _ ≤ ‖s‖ ^ (2 * e i * (a * (C.Δ.totalDegree + 1))) *
            (K * (1 + ‖puiseuxCoord (β i) (e i) s‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) := by
            rw [norm_mul, norm_pow]; gcongr
        _ = K * (‖s‖ ^ (2 * e i) * (1 + ‖puiseuxCoord (β i) (e i) s‖ ^ 2)) ^ (a * (C.Δ.totalDegree + 1)) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ _ := by gcongr
  refine (hg.div (hDMero.pow a)).congr ?_
  filter_upwards [hD] with s hs
  have hDNe : D s ≠ 0 := by
    have := hC.2.1 _ (hmem s hs).1
    rwa [CurveData3.proj_section_eq_branch_map h i hs] at this
  simp only [Pi.div_apply, Pi.pow_apply, Function.comp_apply]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hDNe)

end ArithmeticCore.MilnorWood2.ChartCover2.CuspRegularityAndGrowth
