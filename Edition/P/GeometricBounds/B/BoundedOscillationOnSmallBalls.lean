/- Reading edition
Introduces the property that a function oscillates boundedly along local sections over
balls scaled by a power of the normalized discriminant, proves it is a vector space
property, and extends it to spans.
-/

import P.GeometricBounds.N.NormalizedPolynomialDistanceBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace OscillationEstimates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

private def boundedOscillation (U : BranchedDomain X n) (a : ℕ) (φ : X → ℝ) : Prop := ∃ c > (0 : ℝ), ∃ M : ℝ,
  ∀ ξ r σ, U.IsLocalSection (ball ξ r) σ → r ≤ c * normalizedEvalNorm U.Δ ξ ^ a → ∀ ζ ∈ ball ξ r, |φ (σ ζ) - φ (σ ξ)| ≤ M

private theorem boundedOscillation.mono {a b : ℕ} {φ : X → ℝ} (h : boundedOscillation U a φ) (hab : a ≤ b) : boundedOscillation U b φ := by
  obtain ⟨c, hc, M, h⟩ := h
  obtain ⟨K, hK, hle⟩ := distance_ratio_pow_le_const_mul_pow U.Δ hab
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨c / K, by positivity, M, fun ξ r σ hσ hr => h ξ r σ hσ (hr.trans ?_)⟩
  calc c / K * normalizedEvalNorm U.Δ ξ ^ b ≤ c / K * (K * normalizedEvalNorm U.Δ ξ ^ a) := by
        gcongr
        exact hle ξ
    _ = _ := by field_simp

private theorem boundedOscillation_zero (a : ℕ) : boundedOscillation U a 0 := ⟨1, one_pos, 0, fun _ _ _ _ _ _ _ => by simp⟩

private theorem boundedOscillation.add {a : ℕ} {φ ψ : X → ℝ} (h : boundedOscillation U a φ) (h' : boundedOscillation U a ψ) :
    boundedOscillation U a (φ + ψ) := by
  obtain ⟨c, hc, M, h⟩ := h
  obtain ⟨c', hc', M', h'⟩ := h'
  refine ⟨min c c', lt_min hc hc', M + M', fun ξ r σ hσ hr ζ hζ => ?_⟩
  have h0 : 0 ≤ normalizedEvalNorm U.Δ ξ ^ a := pow_nonneg (normalized_eval_norm_nonneg _ _) _
  have h1 := h ξ r σ hσ (hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h0)) ζ hζ
  have h2 := h' ξ r σ hσ (hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h0)) ζ hζ
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem boundedOscillation.smul {a : ℕ} {φ : X → ℝ} (h : boundedOscillation U a φ) (t : ℝ) : boundedOscillation U a (t • φ) := by
  obtain ⟨c, hc, M, h⟩ := h
  refine ⟨c, hc, |t| * M, fun ξ r σ hσ hr ζ hζ => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h ξ r σ hσ hr ζ hζ) (abs_nonneg t)

theorem span_bounded_oscillation (hDecomp51 : LocalWeightOscillation) (hU : U.IsFiniteCover) {ι : Type} [Finite ι] {B : ι → X → ℝ}
    (hB : ∀ i, U.IsAdmissibleFunction (B i)) : ∃ a : ℕ, 1 ≤ a ∧ ∀ φ ∈ Submodule.span ℝ (range B), ∃ c > (0 : ℝ), ∃ M : ℝ,
      ∀ ξ r σ, U.IsLocalSection (ball ξ r) σ → r ≤ c * normalizedEvalNorm U.Δ ξ ^ a → ∀ ζ ∈ ball ξ r, |φ (σ ζ) - φ (σ ξ)| ≤ M := by
  have h1 : ∀ i, ∃ a, boundedOscillation U a (B i) := fun i => by
    refine Submodule.span_induction (p := fun φ _ => ∃ a, boundedOscillation U a φ) ?_ ⟨0, boundedOscillation_zero 0⟩ ?_ ?_ (hB i)
    · intro φ hφ
      obtain ⟨a, c, hc, h⟩ := hDecomp51 n X U φ hU hφ
      exact ⟨a, c, hc, 1, h⟩
    · rintro φ ψ - - ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨max a b, (ha.mono (le_max_left _ _)).add (hb.mono (le_max_right _ _))⟩
    · rintro t φ - ⟨a, ha⟩
      exact ⟨a, ha.smul t⟩
  choose a ha using h1
  obtain ⟨b, hb⟩ := Finite.bddAbove_range a
  refine ⟨b + 1, Nat.le_add_left _ _, fun φ hφ => ?_⟩
  refine Submodule.span_induction (p := fun φ _ => boundedOscillation U (b + 1) φ) ?_ (boundedOscillation_zero _)
    (fun _ _ _ _ => boundedOscillation.add) (fun t _ _ h => h.smul t) hφ
  rintro _ ⟨i, rfl⟩
  exact (ha i).mono ((hb (mem_range_self i)).trans (Nat.le_succ _))

end OscillationEstimates

end ArithmeticCore.MilnorWood2.ChartCover2
