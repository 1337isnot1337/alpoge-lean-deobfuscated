/- Reading edition
Defines a counting estimate for periodic predicates and a sieve approximation, then
combines them to show that densities of squarefree numbers with a given gap to the next
squarefree form an explicit Cauchy sequence.
-/

module
public import P.Arithmetic.S.SquarefreeSieveGapConstants

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

def PeriodicCountingEstimate : Prop :=
  ∀ (P : ℕ → Prop) (q : ℕ), 0 < q → (∀ m, P (m + q) ↔ P m) → ∀ N : ℕ,
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) - ({m : ℕ | m < q ∧ P m}.ncard : ℝ) / q * N| ≤
      2 * q

def SieveGapPredicatePeriodic : Prop :=
  ∀ z g m : ℕ, isSievedGap z g (m + z.factorial ^ 2) ↔ isSievedGap z g m

def SquarefreeGapSieveApprox : Prop :=
  ∀ z g N : ℕ, 1 ≤ z → 1 ≤ g →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ nextSquarefreeGap m = g}.ncard : ℝ) -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ isSievedGap z g m}.ncard : ℝ)| ≤
      ((g : ℝ) + 1) * ((N : ℝ) / z + Real.sqrt (N + g))

def SieveApproxFromHyps : Prop := NextSquarefreeGapCharacterization → LargePrimeSquareShiftCount → SquarefreeGapSieveApprox

def SquarefreeGapDensityCauchy : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∀ j N N' : ℕ, gapErrorTerm g j ≤ N → gapErrorTerm g j ≤ N' →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ nextSquarefreeGap m = g}.ncard : ℝ) / N -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N' ∧ Squarefree m ∧ nextSquarefreeGap m = g}.ncard : ℝ) / N'| ≤
      1 / ((j : ℝ) + 1)

def GapDensityCauchyFromHyps : Prop :=
  PeriodicCountingEstimate → SieveGapPredicatePeriodic → SquarefreeGapSieveApprox → SquarefreeGapDensityCauchy

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
