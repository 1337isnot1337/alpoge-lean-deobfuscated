/- Reading edition
Defines a natural number bound equal to twice the cube of the degree, independently of the
first argument.
-/

module
public import P.Roth.U.UniformDiophantineBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

def cubicDegreeBound (_n d : ℕ) : ℕ := 2 * d ^ 3

end ArithmeticCore.Roth2.Subspace2
