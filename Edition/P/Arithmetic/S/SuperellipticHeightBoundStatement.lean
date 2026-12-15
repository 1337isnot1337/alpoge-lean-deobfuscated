/- Reading edition
Defines the hyperbolic exponent and degree ranges and states a uniform bound for the
height of x in yᴺ = f(x) using discriminants and coefficient heights.
-/

import P.AdditionalResults.U.UniformNumberFieldAbcStatementsPart3

section

noncomputable section
namespace ArithmeticCore.sourceSuperelliptic
open NumberField IsDedekindDomain Module Polynomial StatementData

section
variable {F : Type} [Field F] [NumberField F]

def coefficientHeightSum4 (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def normalizedLogDiscriminant2 : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

end

def Hyperbolic2 (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def SuperellipticHeightBoundAt2 (m d : ℕ) (C : ℝ) : Prop := ∀ N, Hyperbolic2 N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f →
      f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * normalizedLogDiscriminant2 F + 200 * m ^ 2 * (coefficientHeightSum4 f + 1) + C

def GridBoundary : Prop := ∀ m d, ∃ C, SuperellipticHeightBoundAt2 m d C

end ArithmeticCore.sourceSuperelliptic
