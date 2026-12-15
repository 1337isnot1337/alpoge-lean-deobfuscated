/- Reading edition
Proves weights spanned by bounded derivations are continuous and bounded by multiples of
the log normalized discriminant, giving domination by a·((deg Δ+1)α − log‖Δ‖).
-/

import P.GeometricBounds.N.NormalizedPolynomialDistanceBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace LogGrowth

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

theorem continuous_on_of_nonvanishing_near_cusp (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) {φ : X → ℝ} (hφ : U.IsAdmissibleFunction φ) :
    ContinuousOn φ U.Ω := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨r, W, hW, hB⟩ := hB
    have hc : ContinuousOn (exists_lattice_matrix_factorization W) U.Ω :=
      continuous_sum_norm_sq4.comp_continuousOn
        (continuousOn_pi.2 fun i => (sh n X U hU).2.2.2.2.2.1 (W i) (hW i).1)
    exact (hc.log fun x hx => (hB x hx).1.ne').congr fun x hx => (hB x hx).2
  | zero => exact continuousOn_const
  | add φ ψ _ _ hφ hψ => exact hφ.add hψ
  | smul c φ _ hφ => exact hφ.const_smul c

private theorem log_bounds_of_bounded_derivation (fl : RegularFamilyLowerBound) (hU : U.IsFiniteCover) {B : X → ℝ} (hB : U.IsLogSumOfSquares B) :
    ∃ (a b : ℕ) (C : ℝ), ∀ x ∈ U.Ω, a * Real.log (normalizedEvalNorm U.Δ (U.p x)) ≤ C + B x ∧
      b * Real.log (normalizedEvalNorm U.Δ (U.p x)) + B x ≤ C := by
  obtain ⟨r, W, hW, hB⟩ := hB
  obtain ⟨a, C, hC, ha⟩ := distance_ratio_pow_le_section_norm fl hU hW fun x hx => (hB x hx).1
  obtain ⟨b, C', hC', hb⟩ := exists_uniform_regular_family_bound hW
  refine ⟨a, b * 2, max (Real.log C) (Real.log (r * C' ^ 2)), fun x hx => ?_⟩
  have hρ : 0 < normalizedEvalNorm U.Δ (U.p x) := (distance_ratio_pos_iff _ _).2 (hU.2.1 x hx)
  obtain ⟨hpos, hEq⟩ := hB x hx
  rw [hEq]
  constructor
  · have h := Real.log_le_log (pow_pos hρ a) (ha x hx)
    rw [Real.log_pow, Real.log_mul hC.ne' hpos.ne'] at h
    linarith [le_max_left (Real.log C) (Real.log (r * C' ^ 2))]
  · have h1 : normalizedEvalNorm U.Δ (U.p x) ^ (b * 2) * exists_lattice_matrix_factorization W x ≤ r * C' ^ 2 := by
      calc normalizedEvalNorm U.Δ (U.p x) ^ (b * 2) * exists_lattice_matrix_factorization W x = ∑ i, (normalizedEvalNorm U.Δ (U.p x) ^ b * ‖W i x‖) ^ 2 := by
            simp only [exists_lattice_matrix_factorization, normSq2, Finset.mul_sum, mul_pow, pow_mul]
        _ ≤ ∑ _i : Fin r, C' ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hb i x hx) 2
        _ = r * C' ^ 2 := by simp
    have h := Real.log_le_log (mul_pos (pow_pos hρ _) hpos) h1
    rw [Real.log_mul (pow_pos hρ _).ne' hpos.ne', Real.log_pow] at h
    exact h.trans (le_max_right _ _)

private theorem abs_le_log_discriminant_bound (fl : RegularFamilyLowerBound) (hU : U.IsFiniteCover) {k : ℝ}
    (hk : ∀ x ∈ U.Ω, Real.log (normalizedEvalNorm U.Δ (U.p x)) ≤ k) {φ : X → ℝ} (hφ : U.IsAdmissibleFunction φ) :
    ∃ A ≥ (0 : ℝ), ∃ C : ℝ, ∀ x ∈ U.Ω, |φ x| ≤ A * (k - Real.log (normalizedEvalNorm U.Δ (U.p x))) + C := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨a, b, C, h⟩ := log_bounds_of_bounded_derivation fl hU hB
    refine ⟨a + b, by positivity, C + (a + b) * |k|, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := h x hx
    have hl := sub_nonneg.2 (hk x hx)
    have hk' : 0 ≤ k + |k| := by linarith [neg_abs_le k]
    have ha : (0 : ℝ) ≤ a := a.cast_nonneg
    have hb : (0 : ℝ) ≤ b := b.cast_nonneg
    have hAbsNonneg := abs_nonneg k
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hb hl, mul_nonneg ha hk', mul_nonneg hb hAbsNonneg]
    · nlinarith [mul_nonneg ha hl, mul_nonneg hb hk', mul_nonneg ha hAbsNonneg]
  | zero => exact ⟨0, le_rfl, 0, fun x _ => by simp⟩
  | add φ ψ _ _ hφ hψ =>
    obtain ⟨A, hA, C, h⟩ := hφ
    obtain ⟨A', hA', C', h'⟩ := hψ
    refine ⟨A + A', by positivity, C + C', fun x hx => ?_⟩
    have := abs_add_le (φ x) (ψ x)
    rw [Pi.add_apply]
    linarith [h x hx, h' x hx]
  | smul c φ _ hφ =>
    obtain ⟨A, hA, C, h⟩ := hφ
    refine ⟨|c| * A, by positivity, |c| * C, fun x hx => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg c)

theorem le_alpha_minus_log_discriminant (fl : RegularFamilyLowerBound) (hU : U.IsFiniteCover) {φ : X → ℝ} (hφ : U.IsAdmissibleFunction φ) :
    ∃ a : ℕ, U.Le φ fun x => a * ((U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖) := by
  obtain ⟨K, -, hK⟩ := exists_distance_ratio_bound U.Δ
  have hk : ∀ x ∈ U.Ω, Real.log (normalizedEvalNorm U.Δ (U.p x)) ≤ Real.log K := fun x hx =>
    Real.log_le_log ((distance_ratio_pos_iff _ _).2 (hU.2.1 x hx)) (hK _)
  obtain ⟨A, -, C, h⟩ := abs_le_log_discriminant_bound fl hU hk hφ
  refine ⟨⌈A⌉₊, ⌈A⌉₊ * Real.log K + C, fun x hx => ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil A) (sub_nonneg.2 (hk x hx))
  have h2 := (le_abs_self _).trans (h x hx)
  simp only [← neg_log_distance_ratio_eq (hU.2.1 x hx)]
  linarith

end LogGrowth

end ArithmeticCore.MilnorWood2.ChartCover2
