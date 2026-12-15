/- Reading edition
Defines successive removal of uniformizer expansion coefficients and extracts the
coefficient of degree −1 to compute residues of differentials.
-/

import P.ExplicitBounds.S.SeparatingParametersAndDifferentialDivisors

section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace ArithBounds.FunctionFields2

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

def uniformizerTail (P : Place2 k F) (g : F) : ℕ → F
  | 0 => g
  | n + 1 => (uniformizerTail P g n - algebraMap k F (P.ev (uniformizerTail P g n))) / P.u

def laurentResidue (P : Place2 k F) (g : F) : k :=
  let N : ℕ := (-P.ord2 g).toNat + 1
  P.ev (uniformizerTail P (g * P.u ^ N) (N - 1))

variable (k) in
def derivativeResidue (x : F) (P : Place2 k F) (h : F) : k := laurentResidue P (h * dualDerivation k P.u x)

end ArithBounds.FunctionFields2
