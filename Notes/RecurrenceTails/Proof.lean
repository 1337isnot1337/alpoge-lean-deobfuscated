import Statements.SkolemProblem

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RecurrenceTails

open SkolemProblem.Arithmetic.Roth.Subspace

/-- The positivity component of the packaged statement (its seventh conjunct). -/
theorem positivity_of (sk : SkolemProblem.Statement) :
    PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit := by
  obtain ⟨-, -, -, -, -, -, h⟩ := sk
  exact h

/-- No negative term up to the cutoff is equivalent to global nonnegativity. -/
theorem nonneg_upTo_iff (sk : SkolemProblem.Statement)
    (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) (hu : IsSimpleRecurrence k H a u) :
    (∀ m ≤ signsExplicit k H, 0 ≤ u m) ↔ ∀ m, 0 ≤ u m :=
  -- (→) is the finite check. (←) is restriction to an initial segment.
  ⟨(positivity_of sk).2 k H a u hu, fun h m _ => h m⟩

/-- Eventual nonnegativity is equivalent to nonnegativity of every term from the cutoff on. -/
theorem eventually_nonneg_iff (sk : SkolemProblem.Statement)
    (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) (hu : IsSimpleRecurrence k H a u) :
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) ↔ ∀ m, signsExplicit k H ≤ m → 0 ≤ u m := by
  constructor
  · -- The threshold statement.
    exact (positivity_of sk).1 k H a u hu
  · -- The cutoff itself witnesses `atTop`.
    intro h
    exact Filter.eventually_atTop.2 ⟨signsExplicit k H, h⟩

/-- Either every term is nonnegative, or the first negative term occurs at or before
the cutoff. -/
theorem nonneg_or_first_neg_le (sk : SkolemProblem.Statement)
    (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) (hu : IsSimpleRecurrence k H a u) :
    (∀ m, 0 ≤ u m) ∨
      ∃ m, u m < 0 ∧ (∀ j < m, 0 ≤ u j) ∧ m ≤ signsExplicit k H := by
  classical
  by_cases h : ∀ m, 0 ≤ u m
  · exact Or.inl h
  · right
    -- Some term is negative, so we take the least such index.
    have hex : ∃ m, u m < 0 := by
      push Not at h
      exact h
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_, ?_⟩
    · -- By minimality, every earlier term is nonnegative.
      intro j hj
      exact not_lt.mp (Nat.find_min hex hj)
    · -- If the first negative index were past the cutoff, then every term up to the
      -- cutoff would be nonnegative. The finite check would then give global
      -- nonnegativity, which contradicts `h`.
      by_contra hle
      have hlt : signsExplicit k H < Nat.find hex := not_le.mp hle
      apply h
      apply (positivity_of sk).2 k H a u hu
      intro j hj
      exact not_lt.mp (Nat.find_min hex (lt_of_le_of_lt hj hlt))

end RecurrenceTails

end
