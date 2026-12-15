/- Reading edition
Defines an explicit doubly exponential constant in dimension, rank, degree and parameter,
and states the split subspace gap property with dimension factor four to the power times a
square.
-/

import P.Roth.S.SubspaceTheoremEffectiveStatements

namespace ArithmeticCore.Roth2.Subspace2

def subspaceHeightThresholdFactor (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

def ExplicitSplitSubspaceGap : Prop := UniformSubspaceTwoConstantBound subspaceHeightThresholdFactor fun n => 4 ^ n * (n + 1) ^ 2

end ArithmeticCore.Roth2.Subspace2
