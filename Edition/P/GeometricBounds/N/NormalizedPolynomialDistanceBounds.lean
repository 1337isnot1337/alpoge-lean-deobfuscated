/- Reading edition
Bounds the normalized polynomial value and its powers, rewrites its negative logarithm and
derives uniform growth estimates for finite families of regular functions.
-/

import P.GeometricBounds.H.HolomorphicRegularClosureLemmas

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

variable {n : ℕ}

def normalizedEvalNorm (Δ : MvPolynomial (Fin n) ℂ) (ξ : ComplexVec n) : ℝ :=
  ‖MvPolynomial.eval ξ Δ‖ / (1 + normSq2 ξ) ^ (Δ.totalDegree + 1)

section Polynomial
variable (Δ : MvPolynomial (Fin n) ℂ) (ξ : ComplexVec n)

theorem normalized_eval_norm_nonneg : 0 ≤ normalizedEvalNorm Δ ξ :=
  div_nonneg (norm_nonneg _) (pow_pos (one_add_sum_norm_sq_pos ξ) _).le

theorem distance_ratio_pos_iff : 0 < normalizedEvalNorm Δ ξ ↔ MvPolynomial.eval ξ Δ ≠ 0 := by
  rw [normalizedEvalNorm, div_pos_iff_of_pos_right (pow_pos (one_add_sum_norm_sq_pos ξ) _), norm_pos_iff]

theorem distance_ratio_le_norm_eval : normalizedEvalNorm Δ ξ ≤ ‖MvPolynomial.eval ξ Δ‖ :=
  div_le_self (norm_nonneg _) (one_le_pow₀ (one_le_one_add_sum_norm_sq ξ))

theorem norm_eval_eq_distance_ratio_mul : ‖MvPolynomial.eval ξ Δ‖ = normalizedEvalNorm Δ ξ * (1 + normSq2 ξ) ^ (Δ.totalDegree + 1) :=
  (div_mul_cancel₀ _ (pow_pos (one_add_sum_norm_sq_pos ξ) _).ne').symm

theorem distance_ratio_pow_mul_le_iff (a : ℕ) (t C : ℝ) : normalizedEvalNorm Δ ξ ^ a * t ≤ C ↔
    ‖MvPolynomial.eval ξ Δ‖ ^ a * t ≤ C * (1 + normSq2 ξ) ^ (a * (Δ.totalDegree + 1)) := by
  rw [normalizedEvalNorm, div_pow, div_mul_eq_mul_div, ← pow_mul', div_le_iff₀ (pow_pos (one_add_sum_norm_sq_pos ξ) _)]

theorem exists_distance_ratio_mul_bound : ∃ K ≥ (1 : ℝ), ∀ ξ, normalizedEvalNorm Δ ξ * (1 + normSq2 ξ) ≤ K := by
  obtain ⟨C, -, hC⟩ := exists_pos_norm_eval_le Δ
  refine ⟨max C 1, le_max_right _ _, fun ξ => le_trans ?_ (le_max_left _ _)⟩
  have h := hC ξ
  rw [norm_eval_eq_distance_ratio_mul, pow_succ', ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (pow_pos (one_add_sum_norm_sq_pos ξ) _)

theorem exists_distance_ratio_bound : ∃ K ≥ (1 : ℝ), ∀ ξ, normalizedEvalNorm Δ ξ ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_distance_ratio_mul_bound Δ
  exact ⟨K, hK, fun ξ => (le_mul_of_one_le_right (normalized_eval_norm_nonneg Δ ξ) (one_le_one_add_sum_norm_sq ξ)).trans (h ξ)⟩

theorem distance_ratio_pow_le_const_mul_pow {a b : ℕ} (hab : a ≤ b) : ∃ K ≥ (1 : ℝ), ∀ ξ, normalizedEvalNorm Δ ξ ^ b ≤ K * normalizedEvalNorm Δ ξ ^ a := by
  obtain ⟨K, hK, h⟩ := exists_distance_ratio_bound Δ
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hab
  refine ⟨K ^ c, one_le_pow₀ hK, fun ξ => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (normalized_eval_norm_nonneg Δ ξ) (h ξ) c) (pow_nonneg (normalized_eval_norm_nonneg Δ ξ) a)

end Polynomial

variable {X : Type} {U : BranchedDomain X n}

theorem neg_log_distance_ratio_eq {x : X} (hx : MvPolynomial.eval (U.p x) U.Δ ≠ 0) : -Real.log (normalizedEvalNorm U.Δ (U.p x)) =
    (U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  rw [normalizedEvalNorm, Real.log_div (norm_ne_zero_iff.2 hx) (pow_pos (one_add_sum_norm_sq_pos _) _).ne', Real.log_pow, BranchedDomain.α]
  push_cast
  ring

variable [TopologicalSpace X]

theorem regular_of_distance_ratio_bound {f : X → ℂ} (hf : U.IsRegularAlong f) {a : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, normalizedEvalNorm U.Δ (U.p x) ^ a * ‖f x‖ ≤ C) : U.IsRegularFunction f :=
  ⟨hf, a, C, fun x hx => (distance_ratio_pow_mul_le_iff _ _ _ _ _).1 (h x hx)⟩

theorem exists_uniform_regular_family_bound {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.IsRegularFunction (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω, normalizedEvalNorm U.Δ (U.p x) ^ a * ‖F i x‖ ≤ C := by
  obtain ⟨a, C, hC, hb⟩ := exists_uniform_regular_bound h
  exact ⟨a, C, hC, fun i x hx => (distance_ratio_pow_mul_le_iff _ _ _ _ _).2 (hb i x hx)⟩

theorem distance_ratio_pow_le_section_norm (fl : RegularFamilyLowerBound) (hU : U.IsFiniteCover) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ i, U.IsRegularFunction (W i)) (h : ∀ x ∈ U.Ω, 0 < exists_lattice_matrix_factorization W x) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω, normalizedEvalNorm U.Δ (U.p x) ^ a ≤ C * exists_lattice_matrix_factorization W x := by
  obtain ⟨a, C, hC⟩ := fl n X U r W hU hW h
  refine ⟨a, max C 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
  have h₁ : normalizedEvalNorm U.Δ (U.p x) ^ a * 1 ≤ C * exists_lattice_matrix_factorization W x := by
    rw [distance_ratio_pow_mul_le_iff, mul_one, mul_right_comm]
    exact hC x hx
  rw [mul_one] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h x hx).le)

end ArithmeticCore.MilnorWood2.ChartCover2
