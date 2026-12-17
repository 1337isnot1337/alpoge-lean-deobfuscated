/- Reading edition
Defines a polynomial-exponent variant of the Roth parameter chain, with degree bound
`(N + S + 4) ^ (2 * S + 2)`, and a parameter existence statement for an arbitrary index
function `k` and admissibility predicate. Nothing is proved here.
-/

import P.Roth.R.RothParameterStatements

section

namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues

def polynomialCertificateDegreeBound (S N : ℕ) : ℕ := (N + S + 4) ^ (2 * S + 2)

def polynomialHTwoBound (n d t : ℕ) : ℕ := polynomialCertificateDegreeBound (2 * (n - 1)) (rothBaseParameter n d t) + rothDegreeCorrection n d t + 4 * n

def polynomialRothIndexBound (n d t : ℕ) : ℕ := 6 * polynomialHTwoBound n d t + rothBaseParameter n d t + 8 * (d + 2)

def polynomialRothConstantFromSelection (B : ℕ → ℕ) (n d t : ℕ) : ℕ :=
  fullRangeConstant (logHeightThresholdConstant (B (polynomialRothIndexBound n d t)) (B (polynomialRothIndexBound n d t)) (polynomialRothIndexBound n d t)) d

def RothParametersExistWith (k : ℕ → ℕ → ℕ → ℕ) (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, RothParameterConditions n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      RothNonvanishingHypothesis n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

end ArithBounds.RothTheorem2
