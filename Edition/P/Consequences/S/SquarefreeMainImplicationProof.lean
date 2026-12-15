/- Reading edition
Combines a box density sieve reduction with a tail estimate to establish the main
squarefree density implication for multivariable integer polynomials.
-/

module

public import P.Consequences.S.SieveAndSquarefreeStatementChain

@[expose] public section

namespace ArithmeticResults

theorem squarefree_main_implication : SquarefreeMainImplication := by
  intro hErrorBound19 htail n F hF k hk
  exact hErrorBound19 n F k hk (htail n F hF)

end ArithmeticResults
