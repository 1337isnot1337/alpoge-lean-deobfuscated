/- Reading edition
Defines explicit natural-number constants feeding the subspace theorem, namely integer
approximation, reduced basis, Minkowski second theorem, wedge rigidity, integral point
scaling and Galois closure constants, as polynomial or factorial expressions in the
parameters.
-/

import Mathlib.Data.Nat.Factorial.Basic
section

namespace ArithBounds.SubspaceTheorem2

def integralApproximationDegreeFactor (d : ℕ) : ℕ := 2 * d * (d + 1)

def reducedBasisConstant (C : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := fun n _ d => 2 ^ n * n + n ^ 2 + n * C d

def secondMinkowskiConstant (n R d : ℕ) : ℕ := 6 * ((n + 1) ^ 2 * (d + 1) ^ 2 * (R ^ n + d + 2))

def wedgeRigidityConstant (C₃ : ℕ → ℕ → ℕ → ℕ) (n R d : ℕ) : ℕ :=
  n * C₃ n R d + 16 * (R ^ n + 1) * 2 ^ n * (n + 1) ^ 3

def integralPointScalingConstant (d : ℕ) : ℕ := 2 * d + 2

def galoisClosureConstant (d : ℕ) : ℕ := 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2)

end ArithBounds.SubspaceTheorem2
