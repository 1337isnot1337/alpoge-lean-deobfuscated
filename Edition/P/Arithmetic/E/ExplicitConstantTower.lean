/- Reading edition
Defines a tower of explicit natural number constants, built from polynomial and
exponential expressions in a parameter b and a given growth function, used as thresholds
in the main estimates.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticCore.UniformSelection.ExplicitInequalities2

def quadraticDegreeBound2 (b : ℕ) : ℕ := 3 * (b + 1) ^ 2 + 1

def quadraticExponentBound2 (b : ℕ) : ℕ := 32 * (b + 2) ^ 2

def degreeConstant3 (b : ℕ) : ℕ := 27 * quadraticDegreeBound2 b * b ^ 2 * quadraticExponentBound2 b

def quarticConstant (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def auxQuarticConstant (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def exponentLevel (b : ℕ) : ℕ := b * ((2 * degreeConstant3 b + quadraticExponentBound2 b + b + 3) * quarticConstant b + 2)

def exponentialDegreeBound (b : ℕ) : ℕ := 2 ^ exponentLevel b * b * (exponentLevel b + quadraticExponentBound2 b) + quadraticExponentBound2 b

def primeThreshold (b : ℕ) : ℕ := 2 ^ exponentLevel b + 1

def functionalConstant (ComplexFunction : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := ComplexFunction b (primeThreshold b) * (4 * exponentialDegreeBound b + 1)

def heightBudget4 (ComplexFunction : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := exponentialDegreeBound b + functionalConstant ComplexFunction b

def totalHeightBudget (ComplexFunction : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  heightBudget4 ComplexFunction b + 2 ^ (exponentLevel b + 1) + degreeConstant3 b + 4 * exponentialDegreeBound b + b + 2 * quarticConstant b + 1

def heightBoxCountBound (ComplexFunction : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := 3 * b * (2 * heightBudget4 ComplexFunction b + 1) ^ b

def siegelBoxConstant (b A l D₀ W : ℕ) : ℕ :=
  (b + 2) ^ ((b + 3) * (l + 2)) * (6 * b * (2 * A + 1) ^ b + 1) * (l + D₀ + W + A + b + 2) ^ 2

def finalConstant (ComplexFunction : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + primeThreshold b + 4 * exponentialDegreeBound b + totalHeightBudget ComplexFunction b + (4 * b + 2 + 3 * heightBoxCountBound ComplexFunction b) +
    siegelBoxConstant b (heightBudget4 ComplexFunction b) (exponentLevel b) (degreeConstant3 b) (exponentialDegreeBound b)

def combinedHeightBound (ComplexFunction : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  finalConstant ComplexFunction b + auxQuarticConstant b + 2 * heightBudget4 ComplexFunction b + 2 * (degreeConstant3 b + exponentialDegreeBound b + heightBudget4 ComplexFunction b * b ^ 2) + 1

end ArithmeticCore.UniformSelection.ExplicitInequalities2
