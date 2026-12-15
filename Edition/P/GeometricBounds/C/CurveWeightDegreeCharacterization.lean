/- Reading edition
Characterizes when a fiber-summed weight has a given degree via a logarithmic expansion
bounded off a finite set, and shows degrees are monotone under eventual pointwise sum
comparisons.
-/

import P.GeometricBounds.P.PuncturedRootDiscAndPuiseuxBasics
import P.GeometricBounds.L.LogarithmicBoundAsymptotics

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CurveDegree
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} {C : BranchedDomain X 1} {φ ψ : X → ℝ} {δ δ' : ℝ}

theorem hasDegree_iff_log_expansion (hΔ : C.Δ ≠ 0) : C.HasLogarithmicFiberSumGrowth φ δ ↔ ∃ (a : ℂ →₀ ℝ) (c : ℝ) (T : Set ℂ), T.Finite ∧ ∀ z ∉ T,
    |∑ᶠ x ∈ C.stableLead (fun _ => z), φ x - (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) -
      δ * Real.log (1 + ‖z‖ ^ 2)| ≤ c := by
  constructor
  · rintro ⟨a, c, h⟩
    refine ⟨a, c, _, (CurveData3.finite_univariate_zero_set hΔ).union a.support.finite_toSet, fun z hz => ?_⟩
    have h' := h (fun _ => z) (fun h₀ => hz (Or.inl h₀)) fun h₀ => hz (Or.inr h₀)
    rwa [CurveData3.sum_norm_sq_fin_one] at h'
  · rintro ⟨a, c, T, hT, h⟩
    obtain ⟨c', hc'⟩ := (hT.image fun z => |∑ᶠ x ∈ C.stableLead (fun _ => z), φ x -
      (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) - δ * Real.log (1 + ‖z‖ ^ 2)|).bddAbove
    refine ⟨a, max c c', fun s _ _ => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, s = fun _ => z := ⟨s 0, (CurveData3.const_apply_zero_eq s).symm⟩
    rw [CurveData3.sum_norm_sq_fin_one]
    by_cases hz : z ∈ T
    · exact le_max_of_le_right (hc' (mem_image_of_mem _ hz))
    · exact le_max_of_le_left (h z hz)

theorem degree_le_of_fiber_sum_le (hΔ : C.Δ ≠ 0) (hφ : C.HasLogarithmicFiberSumGrowth φ δ) (hψ : C.HasLogarithmicFiberSumGrowth ψ δ') {T : Set ℂ} (hT : T.Finite)
    {c : ℝ} (h : ∀ z ∉ T, ∑ᶠ x ∈ C.stableLead (fun _ => z), φ x ≤ ∑ᶠ x ∈ C.stableLead (fun _ => z), ψ x + c) : δ ≤ δ' := by
  obtain ⟨a, c₁, T₁, hT₁, h₁⟩ := (hasDegree_iff_log_expansion hΔ).1 hφ
  obtain ⟨a', c₂, T₂, hT₂, h₂⟩ := (hasDegree_iff_log_expansion hΔ).1 hψ
  refine sub_nonpos.1 (degree_nonpos_of_log_bound (a - a') (δ - δ') (c₁ + c₂ + c) ((hT.union hT₁).union hT₂) fun z hz => ?_)
  simp only [mem_union, not_or] at hz
  rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _]
  linarith [h z hz.1.1, (abs_le.1 (h₁ z hz.1.2)).1, (abs_le.1 (h₂ z hz.2)).2]

theorem degree_eq_of_has_degree (hΔ : C.Δ ≠ 0) (h : C.HasLogarithmicFiberSumGrowth φ δ) : C.degree3 φ = δ := by
  have hSetEq : {δ' | C.HasLogarithmicFiberSumGrowth φ δ'} = {δ} := eq_singleton_iff_unique_mem.2 ⟨h, fun δ' h' => le_antisymm
    (degree_le_of_fiber_sum_le hΔ h' h finite_empty (c := 0) fun _ _ => (add_zero _).ge)
    (degree_le_of_fiber_sum_le hΔ h h' finite_empty (c := 0) fun _ _ => (add_zero _).ge)⟩
  rw [BranchedDomain.degree3, hSetEq, csSup_singleton]

end ArithmeticCore.MilnorWood2.ChartCover2.CurveDegree
