/- Reading edition
Derives an integer multiplication characterization from sequences of squares with
prescribed first difference and constant second difference two.
-/

module

public import P.Consequences.D.DiophantineSquareSequenceDefinability

@[expose] public section

namespace ArithmeticResults

private lemma exists_square_sequence_of_iff {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, isSquareProgression M x u ∧ u 0 = y) (x : ℤ) :
    ∃ u : ℕ → ℤ, isSquareProgression M x u ∧ u 0 = x ^ 2 :=
  (hM x (x ^ 2)).1 rfl

private lemma initial_eq_square_of_sequence {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, isSquareProgression M x u ∧ u 0 = y) {x : ℤ}
    {u : ℕ → ℤ} (hu : isSquareProgression M x u) : u 0 = x ^ 2 :=
  (hM x (u 0)).2 ⟨u, hu, rfl⟩

theorem multiplication_of_square_sequences : SquareImpliesProductDefinable := by
  intro M₀ hAllM
  have hM := hAllM M₀ le_rfl
  intro x y z
  constructor
  · rintro rfl
    obtain ⟨u, hu, hu0⟩ := exists_square_sequence_of_iff hM (x + y)
    obtain ⟨v, hWitness, hv0⟩ := exists_square_sequence_of_iff hM x
    obtain ⟨w, hw, hw0⟩ := exists_square_sequence_of_iff hM y
    exact ⟨u, v, w, hu, hWitness, hw, by rw [hu0, hv0, hw0]; ring⟩
  · rintro ⟨u, v, w, hu, hWitness, hw, h⟩
    rw [initial_eq_square_of_sequence hM hu,
      initial_eq_square_of_sequence hM hWitness,
      initial_eq_square_of_sequence hM hw] at h
    have h2 : 2 * (x * y) = 2 * z := by linear_combination h
    exact mul_left_cancel₀ two_ne_zero h2

end ArithmeticResults
