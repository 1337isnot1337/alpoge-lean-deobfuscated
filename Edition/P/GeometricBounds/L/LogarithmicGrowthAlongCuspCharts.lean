/- Reading edition
Establishes integer logarithmic growth coefficients for basic log weights and their
differences, then extends logarithmic growth to their real linear span.
-/

import P.GeometricBounds.M.MeromorphicPullbacksAtCusps

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CuspRegularityAndGrowth
open Hyperbolic2 (ComplexVec normSq2)

section Linear
variable {X : Type} {τ : ℂ → X} {φ ψ : X → ℝ} {a b : ℝ}

theorem asymptotic_slope_add (hφ : HasLogGrowth τ φ a) (hψ : HasLogGrowth τ ψ b) : HasLogGrowth τ (φ + ψ) (a + b) := by
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨d, hd⟩ := hψ
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd] with s hs hs'
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hs hs'))
  congr 1
  rw [Pi.add_apply]
  ring

theorem asymptotic_slope_smul (c : ℝ) (hφ : HasLogGrowth τ φ a) : HasLogGrowth τ (c • φ) (c * a) := by
  obtain ⟨d, hd⟩ := hφ
  refine ⟨|c| * d, ?_⟩
  filter_upwards [hd] with s hs
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg c)

end Linear

variable {X : Type} [TopologicalSpace X] {C : BranchedDomain X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem log_weight_has_int_log_growth (sh : BranchedDomainBasicProperties) (hC : C.IsFiniteCover) (h : C.HasCuspCharts β e σ r) {B : X → ℝ}
    (hB : C.IsLogSumOfSquares B) (i : Fin k) : ∃ a : ℤ, HasLogGrowth (σ i) B a := by
  obtain ⟨m, W, hW, hB⟩ := hB
  have hEventMem : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
    filter_upwards [CurveData3.punctured_root_disc_mem_nhds_ne_zero (h.2.2.1 i).1 h.1] with s hs using ((h.2.2.1 i).2.2.2 s hs).1
  obtain ⟨a, c, hc⟩ := exists_int_log_growth_of_meromorphic (g := fun j => W j ∘ σ i)
    (fun j => meromorphicAt_of_regular_cusp sh hC h (hW j) i) (hEventMem.mono fun s hs => (hB _ hs).1)
  refine ⟨a, c, ?_⟩
  filter_upwards [hEventMem, hc] with s hs hs'
  rwa [(hB _ hs).2]

theorem log_weight_diff_has_int_log_growth (sh : BranchedDomainBasicProperties) (hC : C.IsFiniteCover) (h : C.HasCuspCharts β e σ r) {φ : X → ℝ}
    (hφ : C.IsDifferenceOfLogWeights φ) (i : Fin k) : ∃ a : ℤ, HasLogGrowth (σ i) φ a := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨a, ha⟩ := log_weight_has_int_log_growth sh hC h hB i
  obtain ⟨a', ha'⟩ := log_weight_has_int_log_growth sh hC h hB' i
  refine ⟨a - a', ?_⟩
  simpa [sub_eq_add_neg] using asymptotic_slope_add ha (asymptotic_slope_smul (-1) ha')

theorem log_weight_span_has_log_growth (sh : BranchedDomainBasicProperties) (hC : C.IsFiniteCover) (h : C.HasCuspCharts β e σ r) {φ : X → ℝ}
    (hφ : C.IsAdmissibleFunction φ) (i : Fin k) : ∃ a, HasLogGrowth (σ i) φ a := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact (log_weight_has_int_log_growth sh hC h hB i).elim fun a ha => ⟨a, ha⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add φ ψ _ _ hφ hψ => exact hφ.elim fun a ha => hψ.elim fun b hb => ⟨_, asymptotic_slope_add ha hb⟩
  | smul c φ _ hφ => exact hφ.elim fun a ha => ⟨_, asymptotic_slope_smul c ha⟩

end ArithmeticCore.MilnorWood2.ChartCover2.CuspRegularityAndGrowth
