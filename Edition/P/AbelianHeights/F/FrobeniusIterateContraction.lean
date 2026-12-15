/- Reading edition
Shows an automorphism moving elements by a small valuation factor has p-power iterates
moving them by arbitrarily small factors, using second-order difference estimates.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal

variable {Ψ : Type} [Field Ψ] [Algebra AlgebraicNumbers3 Ψ] {W : Valuation Ψ ℝ≥0} {τ : Ψ ≃ₐ[AlgebraicNumbers3] Ψ} {ρ : ℝ≥0}

private theorem valuation_pow_sub_and_remainder_le (hρ : ρ ≤ 1) (h : ∀ f, W (τ f - f) ≤ ρ * W f) (f : Ψ) (k : ℕ) :
    W ((τ ^ k) f - f) ≤ ρ * W f ∧ W ((τ ^ k) f - f - k * (τ f - f)) ≤ ρ * (ρ * W f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := (h ((τ ^ k) f - f)).trans (mul_le_mul_right ih.1 ρ)
    rw [pow_succ', AlgEquiv.mul_apply]
    constructor
    · rw [show τ ((τ ^ k) f) - f = (τ ((τ ^ k) f - f) - ((τ ^ k) f - f)) + (((τ ^ k) f - f) + (τ f - f)) by
        rw [map_sub]; ring]
      exact W.map_add_le (a.trans (mul_le_of_le_one_left' hρ)) (W.map_add_le ih.1 (h f))
    · rw [show τ ((τ ^ k) f) - f - (k + 1 : ℕ) * (τ f - f) = (τ ((τ ^ k) f - f) - ((τ ^ k) f - f)) +
        ((τ ^ k) f - f - k * (τ f - f)) by rw [map_sub]; push_cast; ring]
      exact W.map_add_le a ih.2

public theorem iterate_contraction_holds : IterateContractionStep := by
  intro _ Ψ _ _ s W τ ρ δ hW hρ hδ h
  have hp : W s.p = s.v s.p := by rw [← hW.1, map_natCast (algebraMap AlgebraicNumbers3 Ψ)]
  have lt : max ρ (s.v s.p) < 1 := max_lt hρ s.lt
  have key (n : ℕ) : ∀ f, W ((τ ^ s.p ^ n) f - f) ≤ max ρ (s.v s.p) ^ (n + 1) * W f := by
    induction n with
    | zero => exact fun f => by simpa using (h f).trans (mul_le_mul_left (le_max_left _ _) _)
    | succ n ih =>
      intro f
      have a := (valuation_pow_sub_and_remainder_le (pow_le_one₀ zero_le lt.le) ih f s.p).2
      rw [pow_succ s.p, pow_mul, ← sub_add_cancel (_ - f) (s.p * ((τ ^ s.p ^ n) f - f)), pow_succ' _ (n + 1), mul_assoc]
      refine W.map_add_le (a.trans (mul_le_mul_left (pow_le_of_le_one zero_le lt.le n.succ_ne_zero) _)) ?_
      rw [map_mul, hp]
      exact mul_le_mul' (le_max_right _ _) (ih f)
  obtain ⟨n₀, h₀⟩ := exists_pow_lt_of_lt_one hδ lt
  exact ⟨n₀, fun n hn f => (key n f).trans (mul_le_mul_left
    ((pow_le_pow_of_le_one zero_le lt.le (hn.trans n.le_succ)).trans h₀.le) _)⟩

end ArithmeticCore.AbelianHeights2.Semistable2
